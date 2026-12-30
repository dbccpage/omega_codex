import Gln.ArtinConjecture.GaloisFields.Families.MinimalComplex.EtaleNeighborhood
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.EigenspaceDimensionSpreading
open ArtinGalois.Fam
open Classical

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem levelwiseAlgebraMap_indicator₂ (X : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator (D := D) (c := c) X) = ind X := by
  funext n
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if n ∈ X then 1 else 0) = (if n ∈ X then 1 else 0)
  split_ifs <;> simp

theorem levelIndicator_of_empty (X : Set ℕ) (h : ∀ n, n ∉ X) : levelIndicator (D := D) (c := c) X = 0 := by
  funext n
  show (if n ∈ X then (1 : LevelWeightDiamondAlgebra D c n) else 0) = 0
  rw [if_neg (h n)]

theorem levelIndicator_idempotent (X : Set ℕ) : levelIndicator (D := D) (c := c) X * levelIndicator X = levelIndicator X := by
  funext n
  show (if n ∈ X then (1 : LevelWeightDiamondAlgebra D c n) else 0) * (if n ∈ X then 1 else 0) = if n ∈ X then 1 else 0
  split_ifs <;> simp

theorem specializedMatrix_zero {R : Type} [CommRing R] (σ : bS D c →+* R) {rk rk' : ℕ → ℕ} (a b : ℕ) :
    matrixFamilyInAlgebra σ a b (fun n => (0 : Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) = 0 := by
  ext i j
  simp only [matrixFamilyInAlgebra, Matrix.zero_apply, dite_eq_ite, ite_self]
  exact map_zero σ

theorem baseChangedDifferential_mul_self (hP : PatternMatrixRingHom) (C : Cx D c H) {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ)
    (hp : C.HasRankPattern σ r) (i : ℕ) : C.baseChangedDifferential σ r (i + 1) * C.baseChangedDifferential σ r i = 0 := by
  obtain ⟨hmono, hmul, -, -, -⟩ := hP B D c R σ
  have h3 : σ (levelIndicator {n | C.rk n i = r i ∧ C.rk n (i + 1) = r (i + 1) ∧ C.rk n (i + 1 + 1) = r (i + 1 + 1)}) = 1 :=
    hmono {n | ∀ i, C.rk n i = r i} _ (fun n (hn : ∀ i, C.rk n i = r i) => ⟨hn i, hn (i + 1), hn (i + 1 + 1)⟩) hp
  have := hmul (fun n => C.rk n i) (fun n => C.rk n (i + 1)) (fun n => C.rk n (i + 1 + 1)) (r i) (r (i + 1))
    (r (i + 1 + 1)) h3 (fun n => C.d n (i + 1)) (fun n => C.d n i)
  simp only [Cx.baseChangedDifferential]
  rw [this]
  simp only [C.dd]
  exact specializedMatrix_zero σ _ _

end ArtinGaloisProofs.EigenspaceDimensionSpreading
