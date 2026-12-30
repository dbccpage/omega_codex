import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.UniqueShuffle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace ArtinGaloisProofs.z6tri

def ExtendByZeroNat₂ {k : ℕ} (u : Fin k → ℝ) (l : ℕ) : ℝ := if h : l < k then u ⟨l, h⟩ else 0
def cornerSimplex (k : ℕ) : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
def UpperOnesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun m l => if m ≤ l then 1 else 0
def UpperOnesLinearMap (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' (UpperOnesMatrix k)

theorem upperOnesMatrix_det (k : ℕ) : (UpperOnesMatrix k).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [UpperOnesMatrix]
  · intro i j hij; simp [UpperOnesMatrix]; exact hij

theorem det_Tl_eq_one (k : ℕ) : LinearMap.det (UpperOnesLinearMap k) = 1 := by rw [UpperOnesLinearMap, LinearMap.det_toLin', upperOnesMatrix_det]

theorem upperOnesLinearMap_apply (k : ℕ) (u : Fin k → ℝ) (m : Fin k) :
    UpperOnesLinearMap k u m = ∑ l, if m ≤ l then u l else 0 := by
  simp [UpperOnesLinearMap, UpperOnesMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem Vext_Tl_eq_sum_Ico {k : ℕ} (u : Fin k → ℝ) {j : ℕ} (hj : j < k) :
    ExtendByZeroNat₂ (UpperOnesLinearMap k u) j = ∑ l ∈ Ico j k, ExtendByZeroNat₂ u l := by
  rw [ExtendByZeroNat₂, dif_pos hj, upperOnesLinearMap_apply]
  have : ∀ l : Fin k, (if (⟨j, hj⟩ : Fin k) ≤ l then u l else 0) =
      (fun l : ℕ => if j ≤ l then ExtendByZeroNat₂ u l else 0) l := by
    intro l; simp [ExtendByZeroNat₂, Fin.le_def, l.isLt]
  rw [Finset.sum_congr rfl fun l _ => this l,
    Fin.sum_univ_eq_sum_range (fun l => if j ≤ l then ExtendByZeroNat₂ u l else 0) k, ← Finset.sum_filter]
  congr 1; ext l; simp only [mem_filter, mem_range, mem_Ico]; tauto

def CoordinateTailSum {k : ℕ} (u : Fin k → ℝ) (j : ℕ) : ℝ := ∑ l ∈ Ico j k, ExtendByZeroNat₂ u l

theorem simp_iff (k : ℕ) (u : Fin k → ℝ) : u ∈ cornerSimplex k ↔ IsAntitoneInUnitInterval k (ExtendByZeroNat₂ (UpperOnesLinearMap k u)) := by
  have hV : ∀ j < k, ExtendByZeroNat₂ (UpperOnesLinearMap k u) j = CoordinateTailSum u j := fun j hj => Vext_Tl_eq_sum_Ico u hj
  have hsum : ∑ i, u i = CoordinateTailSum u 0 := by
    rw [CoordinateTailSum, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]; simp [ExtendByZeroNat₂]
  constructor
  · rintro ⟨h0, h1⟩
    have hnn : ∀ l, 0 ≤ ExtendByZeroNat₂ u l := fun l => by
      unfold ExtendByZeroNat₂; split_ifs
      · exact h0 _
      · exact le_rfl
    refine ⟨fun m l hml hl => ?_, fun m hm => ?_⟩
    · rw [hV l hl, hV m (by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hml) fun i _ _ => hnn i
    · rw [hV m hm]
      refine ⟨Finset.sum_nonneg fun i _ => hnn i, ?_⟩
      calc CoordinateTailSum u m ≤ CoordinateTailSum u 0 := Finset.sum_le_sum_of_subset_of_nonneg
                             (Ico_subset_Ico_left (Nat.zero_le _)) fun i _ _ => hnn i
        _ = ∑ i, u i := hsum.symm
        _ ≤ 1 := h1
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi := i.2
      have e : CoordinateTailSum u i = ExtendByZeroNat₂ u i + CoordinateTailSum u (i + 1) := Finset.sum_eq_sum_Ico_succ_bot hi _
      have hvi : ExtendByZeroNat₂ u i = u i := by simp [ExtendByZeroNat₂]
      rcases Nat.lt_or_ge (i.val + 1) k with h | h
      · have := h1 i (i + 1) (by omega) h; rw [hV _ h, hV _ hi] at this; linarith
      · have hk : i.val + 1 = k := by omega
        have := (h2 i hi).1; rw [hV _ hi] at this
        have hz : CoordinateTailSum u (i.val + 1) = 0 := by rw [hk]; simp [CoordinateTailSum]
        linarith
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · rw [hsum, ← hV 0 hk]; exact (h2 0 hk).2

def SplitCoordinatesEquiv (q q' : ℕ) : (Fin (q + q') → ℝ) ≃ₗ[ℝ] (Fin q → ℝ) × (Fin q' → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)

theorem JL_apply_eq_castAdd_natAdd {q q' : ℕ} (w : Fin (q + q') → ℝ) :
    SplitCoordinatesEquiv q q' w = (fun i => w (Fin.castAdd q' i), fun j => w (Fin.natAdd q j)) := by
  ext i <;> simp [SplitCoordinatesEquiv, LinearEquiv.sumArrowLequivProdArrow, LinearEquiv.funCongrLeft_apply]

theorem JL_symm_apply {q q' : ℕ} (x : Fin q → ℝ) (y : Fin q' → ℝ) :
    (SplitCoordinatesEquiv q q').symm (x, y) = fun r : Fin (q + q') =>
      if h : r.val < q then x ⟨r.val, h⟩ else y ⟨r.val - q, by have := r.isLt; omega⟩ := by
  rw [LinearEquiv.symm_apply_eq, JL_apply_eq_castAdd_natAdd]
  ext i
  · simp [Fin.castAdd]
  · simp [Fin.natAdd]

def ConcatenatedTailSums (q q' : ℕ) (p : (Fin q → ℝ) × (Fin q' → ℝ)) (k : ℕ) : ℝ :=
  if k < q then ExtendByZeroNat₂ (UpperOnesLinearMap q p.1) k else ExtendByZeroNat₂ (UpperOnesLinearMap q' p.2) (k - q)

theorem Dn_congr {n : ℕ} {Z Z' : ℕ → ℝ} (h : ∀ k < n, Z k = Z' k) : IsAntitoneInUnitInterval n Z ↔ IsAntitoneInUnitInterval n Z' := by
  unfold IsAntitoneInUnitInterval; constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun m l hml hl => ?_, fun m hm => ?_⟩
    · rw [← h l hl, ← h m (by omega)]; exact h1 m l hml hl
    · rw [← h m hm]; exact h2 m hm
  · rintro ⟨h1, h2⟩; refine ⟨fun m l hml hl => ?_, fun m hm => ?_⟩
    · rw [h l hl, h m (by omega)]; exact h1 m l hml hl
    · rw [h m hm]; exact h2 m hm

theorem P_iff {q q' : ℕ} (p : (Fin q → ℝ) × (Fin q' → ℝ)) :
    p ∈ cornerSimplex q ×ˢ cornerSimplex q' ↔ IsOrderedOnBothBlocks q q' (ConcatenatedTailSums q q' p) := by
  rw [Set.mem_prod, simp_iff, simp_iff, IsOrderedOnBothBlocks]
  apply and_congr
  · exact Dn_congr fun k hk => by simp [ConcatenatedTailSums, hk]
  · exact Dn_congr fun k hk => by simp [ConcatenatedTailSums]

def cornerSimplexVertex (n i : ℕ) : Fin n → ℝ := fun k => if k.val + 1 = i then 1 else 0
def shuffleMap (q q' : ℕ) (A : Finset ℕ) (u : Fin (q + q') → ℝ) : (Fin q → ℝ) × (Fin q' → ℝ) :=
  ∑ k : Fin (q + q'), u k • (cornerSimplexVertex q (A.filter (· < k.val + 1)).card,
    cornerSimplexVertex q' (k.val + 1 - (A.filter (· < k.val + 1)).card))

theorem shuffleMap_fst_apply {q q' : ℕ} (A : Finset ℕ) (u : Fin (q + q') → ℝ) (l : Fin q) :
    (shuffleMap q q' A u).1 l = ∑ k, u k * (if l.val + 1 = (A.filter (· < k.val + 1)).card then 1 else 0) := by
  simp only [shuffleMap, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, cornerSimplexVertex]

theorem shuffleMap_snd_apply {q q' : ℕ} (A : Finset ℕ) (u : Fin (q + q') → ℝ) (l : Fin q') :
    (shuffleMap q q' A u).2 l = ∑ k, u k *
      (if l.val + 1 = k.val + 1 - (A.filter (· < k.val + 1)).card then 1 else 0) := by
  simp only [shuffleMap, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, cornerSimplexVertex]

theorem sum_ind (c q d : ℕ) :
    ∑ l ∈ Ico c q, (if l + 1 = d then (1:ℝ) else 0) = if c < d ∧ d ≤ q then 1 else 0 := by
  rcases d with _ | e
  · simp
  · have : ∀ l, (l + 1 = e + 1) ↔ (l = e) := fun l => by omega
    simp only [this, Finset.sum_ite_eq', Finset.mem_Ico]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem merge {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (u : Fin (q + q') → ℝ) {m : ℕ} (hm : m < q + q') :
    ConcatenatedTailSums q q' (shuffleMap q q' A u) (shuffleIndex q A m) = ExtendByZeroNat₂ (UpperOnesLinearMap (q + q') u) m := by
  have hR : ExtendByZeroNat₂ (UpperOnesLinearMap (q + q') u) m = ∑ k : Fin (q + q'), u k * (if m ≤ k.val then 1 else 0) := by
    rw [ExtendByZeroNat₂, dif_pos hm, upperOnesLinearMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.le_def]
  rw [hR]
  by_cases hmA : m ∈ A
  · have hc : shuffleIndex q A m = cA A m := if_pos hmA
    have hcq := cA_lt_left_of_mem hA hmA
    rw [hc, ConcatenatedTailSums, if_pos hcq, Vext_Tl_eq_sum_Ico _ hcq]
    have hL : ∀ l ∈ Ico (cA A m) q, ExtendByZeroNat₂ (shuffleMap q q' A u).1 l =
        ∑ k : Fin (q + q'), u k * (if l + 1 = cA A (k.val + 1) then 1 else 0) := by
      intro l hl
      have hlq : l < q := (mem_Ico.1 hl).2
      rw [ExtendByZeroNat₂, dif_pos hlq, shuffleMap_fst_apply]; rfl
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_ind]
    congr 1
    have hk : cA A (k.val + 1) ≤ q :=
      (cA_le_cA_of_le A (by omega : k.val + 1 ≤ q + q')).trans (cA_add_eq_left hA).le
    have : (cA A m < cA A (k.val + 1) ∧ cA A (k.val + 1) ≤ q) ↔ m ≤ k.val := by
      constructor
      · rintro ⟨h1, -⟩; by_contra h2
        have := cA_le_cA_of_le A (show k.val + 1 ≤ m by omega); omega
      · intro h; exact ⟨cA_lt_cA_of_mem hmA (by omega), hk⟩
    simp only [this]
  · have hc : shuffleIndex q A m = q + bC A m := if_neg hmA
    have hbq := bC_lt_right_of_notMem hA hmA hm
    have h1 : ¬ (q + bC A m < q) := by omega
    rw [hc, ConcatenatedTailSums, if_neg h1, Nat.add_sub_cancel_left, Vext_Tl_eq_sum_Ico _ hbq]
    have hL : ∀ l ∈ Ico (bC A m) q', ExtendByZeroNat₂ (shuffleMap q q' A u).2 l =
        ∑ k : Fin (q + q'), u k * (if l + 1 = bC A (k.val + 1) then 1 else 0) := by
      intro l hl
      have hlq : l < q' := (mem_Ico.1 hl).2
      rw [ExtendByZeroNat₂, dif_pos hlq, shuffleMap_snd_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := cA_add_bC_eq_self A (k.val + 1)
      have e : k.val + 1 - (A.filter (· < k.val + 1)).card = bC A (k.val + 1) := by
        unfold cA at this; omega
      rw [e]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_ind]
    congr 1
    have hfull : bC A (q + q') = q' := by
      have := cA_add_bC_eq_self A (q + q'); rw [cA_add_eq_left hA] at this; omega
    have hk : bC A (k.val + 1) ≤ q' := (bC_le_bC_of_le A (by omega : k.val + 1 ≤ q + q')).trans hfull.le
    have : (bC A m < bC A (k.val + 1) ∧ bC A (k.val + 1) ≤ q') ↔ m ≤ k.val := by
      constructor
      · rintro ⟨h1, -⟩; by_contra h2
        have := bC_le_bC_of_le A (show k.val + 1 ≤ m by omega); omega
      · intro h; exact ⟨bC_lt_bC_of_notMem hmA (by omega), hk⟩
    simp only [this]

end ArtinGaloisProofs.z6tri
end
