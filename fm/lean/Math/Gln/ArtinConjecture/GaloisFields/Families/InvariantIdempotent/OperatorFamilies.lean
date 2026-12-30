import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.GroupAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.PolynomialCommutation
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section tr
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] (σ : bS D c →+* R)

theorem specializedMatrix_mul_of_pattern (hP : PatternMatrixRingHom) {k1 k2 k3 : ℕ → ℕ} {a b e : ℕ}
    (h : σ (levelIndicator {n | k1 n = a ∧ k2 n = b ∧ k3 n = e}) = 1)
    (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n) := (hP B D c R σ).2.1 k1 k2 k3 a b e h M N

theorem specializedMatrix_add_of_pattern (hP : PatternMatrixRingHom) {k1 k2 : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N := ((hP B D c R σ).2.2.1 k1 k2 a b M N).1

theorem specializedMatrix_smul_of_pattern (hP : PatternMatrixRingHom) {k1 k2 : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n))
    (x : bS D c) : matrixFamilyInAlgebra σ a b (fun n => x n • M n) = σ x • matrixFamilyInAlgebra σ a b M := ((hP B D c R σ).2.2.1 k1 k2 a b M M).2 x

theorem specializedMatrix_neg (hP : PatternMatrixRingHom) {k1 k2 : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => -M n) = -matrixFamilyInAlgebra σ a b M := by
  have h := specializedMatrix_smul_of_pattern σ hP a b M (-1)
  rw [map_neg, map_one, neg_one_smul] at h
  rw [← h]; congr 1; funext n
  show -M n = (-1 : LevelWeightDiamondAlgebra D c n) • M n
  rw [neg_one_smul]

theorem specializedMatrix_sub_of_pattern (hP : PatternMatrixRingHom) {k1 k2 : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n - N n) = matrixFamilyInAlgebra σ a b M - matrixFamilyInAlgebra σ a b N := by
  rw [sub_eq_add_neg, ← specializedMatrix_neg σ hP, ← specializedMatrix_add_of_pattern σ hP]; congr 1; funext n; rw [sub_eq_add_neg]

theorem specializedMatrix_comp_eq_map {R' : Type} [CommRing R'] (f : R →+* R') {k1 k2 : ℕ → ℕ} (a b : ℕ)
    (M : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra (f.comp σ) a b M = (matrixFamilyInAlgebra σ a b M).map f := by
  ext i j; rfl

variable (C : Cx D c H) (r : ℕ → ℕ)

def trF (F : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r i) (fun n => F n i)

variable {C σ r}

theorem indicator_three_ranks_eq_one_of_pattern (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (i j k : ℕ) :
    σ (levelIndicator {n | C.rk n i = r i ∧ C.rk n j = r j ∧ C.rk n k = r k}) = 1 :=
  (hP B D c R σ).1 _ _ (fun n hn => by
    simp only [Set.mem_setOf_eq] at hn ⊢; exact ⟨hn i, hn j, hn k⟩) hpat

theorem rank_pattern_indicator_eq_one (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (i : ℕ) : σ (levelIndicator {n | C.rk n i = r i}) = 1 :=
  (hP B D c R σ).1 _ _ (fun n hn => by
    simp only [Set.mem_setOf_eq] at hn ⊢; exact hn i) hpat

theorem specializedFamily_mul (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (F G : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) :
    trF σ C r (fun n i => F n i * G n i) = fun i => trF σ C r F i * trF σ C r G i := by
  funext i
  exact (specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n i) (k3 := fun n => C.rk n i)
    (indicator_three_ranks_eq_one_of_pattern hP hpat i i i) (fun n => F n i) (fun n => G n i)).symm

theorem specializedFamily_add (hP : PatternMatrixRingHom) (F G : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) :
    trF σ C r (fun n i => F n i + G n i) = fun i => trF σ C r F i + trF σ C r G i := by
  funext i; exact specializedMatrix_add_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n i) _ _ _ _

theorem specializedFamily_one (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) :
    trF σ C r (fun n i => (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))) = fun i => 1 := by
  funext i; exact (hP B D c R σ).2.2.2.1 (fun n => C.rk n i) (r i) (rank_pattern_indicator_eq_one hP hpat i)

theorem specializedFamily_smul_one (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (x : bS D c) :
    trF σ C r (fun n i => x n • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))) = fun i => σ x • 1 := by
  funext i
  have := specializedMatrix_smul_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n i) (r i) (r i) (fun n => 1) x
  unfold trF; rw [this]; congr 1; exact (hP B D c R σ).2.2.2.1 (fun n => C.rk n i) (r i) (rank_pattern_indicator_eq_one hP hpat i)

theorem isChain_specializedFamily (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (F : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (hF : ∀ n, IsChain (C.d n) (F n)) : IsChain (C.baseChangedDifferential σ r) (trF σ C r F) := by
  intro i
  unfold Cx.baseChangedDifferential trF
  rw [specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n i) (k3 := fun n => C.rk n (i+1))
      (indicator_three_ranks_eq_one_of_pattern hP hpat i i (i+1)),
    specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n i) (k2 := fun n => C.rk n (i+1)) (k3 := fun n => C.rk n (i+1))
      (indicator_three_ranks_eq_one_of_pattern hP hpat i (i+1) (i+1))]
  congr 1; funext n; exact hF n i

theorem chainHomotopic_trF (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (F G : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (h : ∀ n, ChainHomotopic (C.d n) (F n) (G n)) : ChainHomotopic (C.baseChangedDifferential σ r) (trF σ C r F) (trF σ C r G) := by
  choose hh h0 hs using h
  refine ⟨fun i => matrixFamilyInAlgebra σ (r (i+1)) (r i) (fun n => hh n i), ?_, fun i => ?_⟩
  · unfold trF Cx.baseChangedDifferential
    rw [← specializedMatrix_sub_of_pattern σ hP, specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n 0) (k2 := fun n => C.rk n 1) (k3 := fun n => C.rk n 0)
      (indicator_three_ranks_eq_one_of_pattern hP hpat 0 1 0)]
    congr 1; funext n; exact h0 n
  · unfold trF Cx.baseChangedDifferential
    rw [← specializedMatrix_sub_of_pattern σ hP, specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n (i+1)) (k2 := fun n => C.rk n i)
        (k3 := fun n => C.rk n (i+1)) (indicator_three_ranks_eq_one_of_pattern hP hpat (i+1) i (i+1)),
      specializedMatrix_mul_of_pattern σ hP (k1 := fun n => C.rk n (i+1)) (k2 := fun n => C.rk n (i+1+1)) (k3 := fun n => C.rk n (i+1))
        (indicator_three_ranks_eq_one_of_pattern hP hpat (i+1) (i+1+1) (i+1)), ← specializedMatrix_add_of_pattern σ hP]
    congr 1; funext n; exact hs n i

end tr
end ArtinGaloisProofs.IdempotentChainMapExistence
