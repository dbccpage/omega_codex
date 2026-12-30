import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.MatrixFamilies
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section chainHomotopic_sq_pow_smul
variable {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)

theorem chainHomotopic_symm_of_homotopic {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [← neg_sub, h0]; simp [Matrix.neg_mul]
  · rw [← neg_sub, hs i]; simp [Matrix.neg_mul, Matrix.mul_neg]; abel

theorem chainHomotopic_trans_of_homotopic {t t' t'' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d t' t'') :
    ChainHomotopic d t t'' := by
  obtain ⟨h, h0, hs⟩ := h1
  obtain ⟨k, k0, ks⟩ := h2
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · have : t 0 - t'' 0 = (t 0 - t' 0) + (t' 0 - t'' 0) := by abel
    rw [this, h0, k0, Matrix.add_mul]
  · have : t (i+1) - t'' (i+1) = (t (i+1) - t' (i+1)) + (t' (i+1) - t'' (i+1)) := by abel
    rw [this, hs i, ks i, Matrix.mul_add, Matrix.add_mul]; abel
end chainHomotopic_sq_pow_smul

section cx
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {R : Type} [CommRing R]
  (σ : bS D c →+* R) (r : ℕ → ℕ)

theorem specializedMatrix_zero_family {A : Type} [CommRing A] (τ : bS D c →+* A) {rk rk' : ℕ → ℕ} (a b : ℕ) :
    matrixFamilyInAlgebra τ a b (fun n => (0 : Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) = 0 := by
  ext i j
  rw [specializedMatrix_apply_eq_paddedEntryFamily, Matrix.zero_apply, ← map_zero τ]
  congr 1
  refine levelProduct_ext fun n => ?_
  rw [evalLevel_paddedEntryFamily, map_zero]
  split_ifs <;> rfl

theorem indicator_rank_pattern_eq_one (hP : C.HasRankPattern σ r) : σ (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1 := hP

theorem baseChangedDifferential_sq_eq_zero (hP : C.HasRankPattern σ r) (i : ℕ) : C.baseChangedDifferential σ r (i + 1) * C.baseChangedDifferential σ r i = 0 := by
  unfold Cx.baseChangedDifferential
  rw [specializedMatrix_mul σ _ hP (fun n hn => hn i) (fun n hn => hn (i + 1)) (fun n hn => hn (i + 1 + 1))]
  have : (fun n => C.d n (i + 1) * C.d n i) = fun n => 0 := funext fun n => C.dd n i
  rw [this, specializedMatrix_zero_family]

theorem chain_S (hP : C.HasRankPattern σ r) (T : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (hT : ∀ n, IsChain (C.d n) (T n)) : IsChain (C.baseChangedDifferential σ r) (fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => T n i)) := by
  intro i
  unfold Cx.baseChangedDifferential
  rw [specializedMatrix_mul σ _ hP (fun n hn => hn i) (fun n hn => hn i) (fun n hn => hn (i + 1)),
    specializedMatrix_mul σ _ hP (fun n hn => hn i) (fun n hn => hn (i + 1)) (fun n hn => hn (i + 1))]
  have : (fun n => C.d n i * T n i) = fun n => T n (i + 1) * C.d n i := funext fun n => hT n i
  rw [this]

theorem chainHomotopic_matS (hP : C.HasRankPattern σ r) (A A' : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (hA : ∀ n, ChainHomotopic (C.d n) (A n) (A' n)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => A n i)) (fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => A' n i)) := by
  choose hm h0 hs using hA
  refine ⟨fun i => matrixFamilyInAlgebra σ (r (i + 1)) (r i) (fun n => hm n i), ?_, fun i => ?_⟩
  · unfold Cx.baseChangedDifferential
    rw [← specializedMatrix_sub, specializedMatrix_mul σ _ hP (fun n hn => hn 0) (fun n hn => hn 1) (fun n hn => hn 0)]
    have : (fun n => A n 0 - A' n 0) = fun n => hm n 0 * C.d n 0 := funext h0
    rw [this]
  · unfold Cx.baseChangedDifferential
    rw [← specializedMatrix_sub, specializedMatrix_mul σ _ hP (fun n hn => hn (i + 1)) (fun n hn => hn i) (fun n hn => hn (i + 1)),
      specializedMatrix_mul σ _ hP (fun n hn => hn (i + 1)) (fun n hn => hn (i + 1 + 1)) (fun n hn => hn (i + 1)), ← specializedMatrix_add]
    have : (fun n => A n (i + 1) - A' n (i + 1)) = fun n => C.d n i * hm n i + hm n (i + 1) * C.d n (i + 1) :=
      funext fun n => hs n i
    rw [this]

theorem tR_chain (hP : C.HasRankPattern σ r) (t : bT D c) : IsChain (C.baseChangedDifferential σ r) (C.tR σ r t) :=
  chain_S C σ r hP (fun n i => C.opT n (t.at n) i) (fun n => C.opT_isChain n (t.at n))

theorem isChain_baseChangedHeckeOperator (hP : C.HasRankPattern σ r) (h : H) : IsChain (C.baseChangedDifferential σ r) (C.hR σ r h) :=
  chain_S C σ r hP (fun n i => C.opH n h i) (fun n => C.opHc n h)

theorem tR_mul (hP : C.HasRankPattern σ r) (s t : bT D c) :
    (fun i => C.tR σ r s i * C.tR σ r t i) = fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (s.at n) i * C.opT n (t.at n) i) := by
  funext i
  unfold Cx.tR
  rw [specializedMatrix_mul σ _ hP (fun n hn => hn i) (fun n hn => hn i) (fun n hn => hn i)]

theorem tR_comm (hP : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.tR σ r s i * C.tR σ r t i) (fun i => C.tR σ r t i * C.tR σ r s i) := by
  rw [tR_mul C σ r hP s t, tR_mul C σ r hP t s]
  have h1 := chainHomotopic_matS C σ r hP _ _ fun n => C.opT_mul n (s.at n) (t.at n)
  have h2 := chainHomotopic_matS C σ r hP _ _ fun n => C.opT_mul n (t.at n) (s.at n)
  have e : (fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (s.at n * t.at n) i)) =
      (fun i => matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (t.at n * s.at n) i)) := by
    funext i; congr 1; funext n; rw [mul_comm]
  rw [e] at h1
  exact chainHomotopic_trans_of_homotopic _ (chainHomotopic_symm_of_homotopic _ h1) h2

end cx
end ArtinGaloisProofs.GeneralisedEigenspaceDimension
