import OMAStatements.S_mo_429021

namespace MapFactorizations

abbrev Factorization {A C : Type*} (B : Type*) (h : A → C) :=
  {p : (A → B) × (B → C) // p.2 ∘ p.1 = h}

def fiberEquiv {A B C : Type*} (h : A → C) :
    Factorization B h ≃ ((g : B → C) × ((x : A) → {y : B // g y = h x})) where
  toFun p := ⟨p.1.2, fun x => ⟨p.1.1 x, congrFun p.2 x⟩⟩
  invFun p := ⟨(fun x => (p.2 x).1, p.1), funext fun x => (p.2 x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (h : A → C) :
    Fintype.card (Factorization B h) =
      ∑ g : B → C, ∏ x : A, Fintype.card {y : B // g y = h x} := by
  classical
  rw [Fintype.card_congr (fiberEquiv (B := B) h)]
  simp only [Fintype.card_sigma, Fintype.card_pi]

/-- The count depends on the prescribed map only through its fiber sizes. -/
theorem count_by_fiber_sizes {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (h : A → C) :
    Fintype.card (Factorization B h) =
      ∑ g : B → C, ∏ j : C,
        (Fintype.card {y : B // g y = j}) ^ (Fintype.card {x : A // h x = j}) := by
  rw [count]
  apply Finset.sum_congr rfl
  intro g _
  simpa using (Fintype.prod_fiberwise' h (fun j => Fintype.card {y : B // g y = j})).symm

end MapFactorizations

theorem OMA.solution : type_of% @OMA.S_mo_429021.main := by
  intro a b c h
  exact MapFactorizations.count_by_fiber_sizes (B := Fin b) h
