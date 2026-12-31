import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.ExtraDegeneracyDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial SimplexCategory Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ZeroExtraDeg

variable {X : SimplicialObject C} (E : ZeroExtraDeg X)

def hh (n : ℕ) : Fin (n + 1) → (X _⦋n⦌ ⟶ X _⦋n + 1⦌) := match n with
  | 0 => fun _ => E.e 0
  | n + 1 => Fin.cases (E.e (n + 1)) (fun j => X.δ 0 ≫ hh n j ≫ E.e (n + 1))

@[simp]
theorem extraDegeneracy_homotopy_zero (n : ℕ) : E.hh n 0 = E.e n := by
  cases n <;> rfl

@[simp]
theorem extraDegeneracy_homotopy_succ (n : ℕ) (j : Fin (n + 1)) : E.hh (n + 1) j.succ = X.δ 0 ≫ E.hh n j ≫ E.e (n + 1) := rfl

theorem homotopy_last_comp_face_last (n : ℕ) : E.hh n (Fin.last n) ≫ X.δ (Fin.last (n + 1)) = 0 := by
  induction n with
  | zero => exact E.e_zero_δ_one
  | succ n ih =>
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, extraDegeneracy_homotopy_succ,
      show Fin.last (n + 2) = (Fin.last (n + 1)).succ from rfl, Category.assoc, Category.assoc,
      E.e_δ_succ, ← Category.assoc (E.hh n _), ih]
    simp

theorem homotopy_comp_degeneracy_zero (n : ℕ) (j : Fin (n + 1)) : E.hh n j ≫ X.σ 0 = E.hh n j ≫ E.e (n + 1) := by
  cases n with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simpa using E.e_σ_zero 0
  | succ n =>
    cases j using Fin.cases with
    | zero => simpa using E.e_σ_zero (n + 1)
    | succ j => simp only [extraDegeneracy_homotopy_succ, Category.assoc, E.e_σ_zero]

theorem homotopy_succ_comp_face_zero (n : ℕ) (j : Fin (n + 1)) :
    E.hh (n + 1) j.succ ≫ X.δ 0 = X.δ 0 ≫ E.hh n j := by
  rw [extraDegeneracy_homotopy_succ, Category.assoc, Category.assoc, E.e_δ_zero, Category.comp_id]

theorem homotopy_succ_comp_face_castSucc (n : ℕ) : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc →
    E.hh (n + 1) j.succ ≫ X.δ i.castSucc = X.δ i ≫ E.hh n j := by
  induction n with
  | zero =>
    intro i j hij
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain rfl : i = 0 := by
      rw [Fin.le_iff_val_le_val] at hij
      ext
      simp at hij ⊢
      omega
    exact E.homotopy_succ_comp_face_zero 0 0
  | succ n ih =>
    intro i j hij
    cases i using Fin.cases with
    | zero => exact E.homotopy_succ_comp_face_zero (n + 1) j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        rw [Fin.le_iff_val_le_val] at hij
        simp at hij
      | succ j =>
        have hij' : i ≤ j.castSucc := by
          rw [← Fin.succ_castSucc] at hij
          exact Fin.succ_le_succ_iff.mp hij
        rw [extraDegeneracy_homotopy_succ, Category.assoc, Category.assoc, ← Fin.succ_castSucc, E.e_δ_succ,
          ← Category.assoc (E.hh (n + 1) j.succ), ih i j hij', extraDegeneracy_homotopy_succ]
        have := X.δ_comp_δ (n := n) (i := 0) (j := i) (Fin.zero_le _)
        simp only [Fin.castSucc_zero] at this
        rw [← Category.assoc (X.δ i.succ), this]
        simp only [Category.assoc]

theorem homotopy_succ_comp_face_castSucc_succ (n : ℕ) : ∀ (j : Fin (n + 1)),
    E.hh (n + 1) j.succ ≫ X.δ j.castSucc.succ = E.hh (n + 1) j.castSucc ≫ X.δ j.castSucc.succ := by
  induction n with
  | zero =>
    intro j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp only [extraDegeneracy_homotopy_succ, Fin.castSucc_zero, extraDegeneracy_homotopy_zero, Category.assoc]
    rw [E.e_δ_succ, ← Category.assoc (E.e 0), E.e_δ_zero, Category.id_comp]
  | succ n ih =>
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [extraDegeneracy_homotopy_succ, Fin.castSucc_zero, extraDegeneracy_homotopy_zero, Category.assoc]
      rw [E.e_δ_succ, ← Category.assoc (E.e (n + 1)), E.e_δ_zero, Category.id_comp]
    | succ j =>
      have e1 : (j.succ.castSucc : Fin (n + 3)) = j.castSucc.succ := (Fin.succ_castSucc j).symm
      rw [e1, E.extraDegeneracy_homotopy_succ (n + 1) j.succ, E.extraDegeneracy_homotopy_succ (n + 1) j.castSucc]
      simp only [Category.assoc]
      rw [E.e_δ_succ (n + 1) j.castSucc.succ, ← Category.assoc (E.hh (n + 1) j.succ), ih j,
        Category.assoc]

theorem homotopy_castSucc_comp_face_succ (n : ℕ) : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i →
    E.hh (n + 1) j.castSucc ≫ X.δ i.succ = X.δ i ≫ E.hh n j := by
  induction n with
  | zero =>
    intro i j hji
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp only [Fin.castSucc_zero, extraDegeneracy_homotopy_zero]
    exact E.e_δ_succ 0 i
  | succ n ih =>
    intro i j hji
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, extraDegeneracy_homotopy_zero]
      exact E.e_δ_succ (n + 1) i
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        exfalso
        rw [Fin.lt_def] at hji
        simp at hji
      | succ i =>
        have hji' : j.castSucc < i := by
          rw [← Fin.succ_castSucc] at hji
          exact Fin.succ_lt_succ_iff.mp hji
        rw [← Fin.succ_castSucc, extraDegeneracy_homotopy_succ, Category.assoc, Category.assoc, E.e_δ_succ,
          ← Category.assoc (E.hh (n + 1) j.castSucc), ih i j hji', extraDegeneracy_homotopy_succ]
        have := X.δ_comp_δ (n := n) (i := 0) (j := i) (Fin.zero_le _)
        simp only [Fin.castSucc_zero] at this
        rw [← Category.assoc (X.δ i.succ), this]
        simp only [Category.assoc]

theorem homotopy_comp_degeneracy_castSucc (n : ℕ) : ∀ (i j : Fin (n + 1)), i ≤ j →
    E.hh n j ≫ X.σ i.castSucc = X.σ i ≫ E.hh (n + 1) j.succ := by
  induction n with
  | zero =>
    intro i j hij
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [Fin.castSucc_zero, homotopy_comp_degeneracy_zero, extraDegeneracy_homotopy_succ, ← Category.assoc (X.σ 0),
      show (X.σ 0 ≫ X.δ 0 : X _⦋0⦌ ⟶ _) = 𝟙 _ from X.δ_comp_σ_self (i := 0), Category.id_comp]
  | succ n ih =>
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, homotopy_comp_degeneracy_zero, extraDegeneracy_homotopy_succ, ← Category.assoc (X.σ 0),
        show (X.σ 0 ≫ X.δ 0 : X _⦋n + 1⦌ ⟶ _) = 𝟙 _ from X.δ_comp_σ_self (i := 0), Category.id_comp]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        rw [Fin.le_iff_val_le_val] at hij
        simp at hij
      | succ j =>
        have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
        rw [E.extraDegeneracy_homotopy_succ n j, Category.assoc, Category.assoc, ← Fin.succ_castSucc, E.e_σ_succ,
          ← Category.assoc (E.hh n j), ih i j hij', E.extraDegeneracy_homotopy_succ (n + 1) j.succ]
        have := X.δ_comp_σ_of_le (n := n) (i := 0) (j := i) (Fin.zero_le _)
        simp only [Fin.castSucc_zero] at this
        rw [← Category.assoc (X.σ i.succ), this]
        simp only [Category.assoc]

theorem homotopy_comp_degeneracy_succ (n : ℕ) : ∀ (i j : Fin (n + 1)), j ≤ i →
    E.hh n j ≫ X.σ i.succ = X.σ i ≫ E.hh (n + 1) j.castSucc := by
  induction n with
  | zero =>
    intro i j hji
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp only [Fin.castSucc_zero, extraDegeneracy_homotopy_zero]
    exact E.e_σ_succ 0 i
  | succ n ih =>
    intro i j hji
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, extraDegeneracy_homotopy_zero]
      exact E.e_σ_succ (n + 1) i
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        exfalso
        rw [Fin.le_iff_val_le_val] at hji
        simp at hji
      | succ i =>
        have hji' : j ≤ i := Fin.succ_le_succ_iff.mp hji
        rw [E.extraDegeneracy_homotopy_succ n j, Category.assoc, Category.assoc, E.e_σ_succ,
          ← Category.assoc (E.hh n j), ih i j hji', ← Fin.succ_castSucc, E.extraDegeneracy_homotopy_succ (n + 1) j.castSucc]
        have := X.δ_comp_σ_of_le (n := n) (i := 0) (j := i) (Fin.zero_le _)
        simp only [Fin.castSucc_zero] at this
        rw [← Category.assoc (X.σ i.succ), this]
        simp only [Category.assoc]

def homotopy : SimplicialObject.Homotopy (0 : X ⟶ X) (𝟙 X) where
  h {n} i := E.hh n i
  h_zero_comp_δ_zero n := by
    rw [extraDegeneracy_homotopy_zero, E.e_δ_zero]
    rfl
  h_last_comp_δ_last n := by
    rw [E.homotopy_last_comp_face_last]
    rfl
  h_succ_comp_δ_castSucc_of_lt i j hij := E.homotopy_succ_comp_face_castSucc _ i j hij
  h_succ_comp_δ_castSucc_succ j := E.homotopy_succ_comp_face_castSucc_succ _ j
  h_castSucc_comp_δ_succ_of_lt i j hji := E.homotopy_castSucc_comp_face_succ _ i j hji
  h_comp_σ_castSucc_of_le i j hij := E.homotopy_comp_degeneracy_castSucc _ i j hij
  h_comp_σ_succ_of_lt i j hji := E.homotopy_comp_degeneracy_succ _ i j hji

end ZeroExtraDeg

section Algebra

variable {X Y : SimplicialObject C}

def hAdd {f g f' g' : X ⟶ Y} (H : SimplicialObject.Homotopy f g) (H' : SimplicialObject.Homotopy f' g') :
    SimplicialObject.Homotopy (f + f') (g + g') where
  h i := H.h i + H'.h i
  h_zero_comp_δ_zero n := by simp [Preadditive.add_comp]
  h_last_comp_δ_last n := by simp [Preadditive.add_comp]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    simp [Preadditive.add_comp, Preadditive.comp_add, H.h_succ_comp_δ_castSucc_of_lt i j hij,
      H'.h_succ_comp_δ_castSucc_of_lt i j hij]
  h_succ_comp_δ_castSucc_succ j := by
    rw [Preadditive.add_comp, Preadditive.add_comp, H.h_succ_comp_δ_castSucc_succ,
      H'.h_succ_comp_δ_castSucc_succ]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    simp [Preadditive.add_comp, Preadditive.comp_add, H.h_castSucc_comp_δ_succ_of_lt i j hji,
      H'.h_castSucc_comp_δ_succ_of_lt i j hji]
  h_comp_σ_castSucc_of_le i j hij := by
    simp [Preadditive.add_comp, Preadditive.comp_add, H.h_comp_σ_castSucc_of_le i j hij,
      H'.h_comp_σ_castSucc_of_le i j hij]
  h_comp_σ_succ_of_lt i j hji := by
    simp [Preadditive.add_comp, Preadditive.comp_add, H.h_comp_σ_succ_of_lt i j hji,
      H'.h_comp_σ_succ_of_lt i j hji]

def hNeg {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g) : SimplicialObject.Homotopy (-f) (-g) where
  h i := -H.h i
  h_zero_comp_δ_zero n := by simp [Preadditive.neg_comp]
  h_last_comp_δ_last n := by simp [Preadditive.neg_comp]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    simp [Preadditive.neg_comp, Preadditive.comp_neg, H.h_succ_comp_δ_castSucc_of_lt i j hij]
  h_succ_comp_δ_castSucc_succ j := by
    rw [Preadditive.neg_comp, Preadditive.neg_comp, H.h_succ_comp_δ_castSucc_succ]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    simp [Preadditive.neg_comp, Preadditive.comp_neg, H.h_castSucc_comp_δ_succ_of_lt i j hji]
  h_comp_σ_castSucc_of_le i j hij := by
    simp [Preadditive.neg_comp, Preadditive.comp_neg, H.h_comp_σ_castSucc_of_le i j hij]
  h_comp_σ_succ_of_lt i j hji := by
    simp [Preadditive.neg_comp, Preadditive.comp_neg, H.h_comp_σ_succ_of_lt i j hji]

def hOfEq {f g : X ⟶ Y} (h : f = g) : SimplicialObject.Homotopy f g :=
  h ▸ SimplicialObject.Homotopy.refl f

end Algebra

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
