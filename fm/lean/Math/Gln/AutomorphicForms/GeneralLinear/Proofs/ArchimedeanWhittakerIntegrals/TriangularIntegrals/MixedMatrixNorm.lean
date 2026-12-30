import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.Integrability

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMixedIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

abbrev E3 (𝕜 : Type) (n r : ℕ) : Type := (Tri r → 𝕜) × 𝕜 × (Fin (n - 2 - r) → 𝕜)

theorem Av_apply_of_ne_last_row (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (a c : Fin n) (h : a.val + 1 ≠ n) : RotatedFirstRowMatrix j p a c = if a = c then 1 else 0 := by
  have h0 : (finRotate n a).val ≠ 0 := by rw [rot, if_neg h]; omega
  unfold RotatedFirstRowMatrix Au; rw [if_neg h0]
  by_cases e : a = c
  · rw [if_pos e, if_pos (by rw [e])]
  · rw [if_neg e, if_neg ((finRotate n).injective.ne e)]

theorem Av_last_row_eq_zero_of_le (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (a c : Fin n) (h : a.val + 1 = n) (hc : c.val ≤ j) (hn : j + 2 ≤ n) : RotatedFirstRowMatrix j p a c = 0 := by
  have h0 : (finRotate n a).val = 0 := by rw [rot, if_pos h]
  have h1 : (finRotate n c).val = c.val + 1 := by rw [rot, if_neg (by omega)]
  unfold RotatedFirstRowMatrix Au; rw [if_pos h0, if_neg (by omega), dif_neg (by omega)]

theorem Av_apply_last_last (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hn : j + 2 ≤ n) : RotatedFirstRowMatrix j p (⟨n - 1, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ = p.1 := by
  have h0 : (finRotate n ⟨n - 1, by omega⟩).val = 0 := by rw [rot, if_pos (by show n - 1 + 1 = n; omega)]
  unfold RotatedFirstRowMatrix Au; rw [if_pos h0, if_pos h0]

theorem Av_last_row_apply (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hn : j + 2 ≤ n) (i : Fin (n - 2 - j)) :
    RotatedFirstRowMatrix j p (⟨n - 1, by omega⟩ : Fin n) ⟨i.val + j + 1, by have := i.isLt; omega⟩ = p.2 i := by
  have hi := i.isLt
  have h0 : (finRotate n ⟨n - 1, by omega⟩).val = 0 := by rw [rot, if_pos (by show n - 1 + 1 = n; omega)]
  have hc : (finRotate n ⟨i.val + j + 1, by omega⟩).val = i.val + j + 2 := by
    rw [rot, if_neg (by show i.val + j + 1 + 1 ≠ n; omega)]
  unfold RotatedFirstRowMatrix Au
  rw [if_pos h0, if_neg (by omega), dif_pos (by omega)]
  have e2 : (⟨(finRotate n ⟨i.val + j + 1, by omega⟩).val - (j + 2), by omega⟩ : Fin (n - 2 - j)) = i := Fin.ext (by simp only [hc]; omega)
  rw [e2]

theorem AL_apply_of_le_row (b : Tri r → 𝕜) (a c : Fin n) (h : r ≤ a.val) : (LowerTriangularBlockExtension b : Mx n 𝕜) a c = if a = c then 1 else 0 := by
  unfold LowerTriangularBlockExtension; rw [dif_neg (fun e => by omega)]

theorem AL_apply_of_le_col (b : Tri r → 𝕜) (a c : Fin n) (h : r ≤ c.val) : (LowerTriangularBlockExtension b : Mx n 𝕜) a c = if a = c then 1 else 0 := by
  unfold LowerTriangularBlockExtension; rw [dif_neg (fun e => by omega)]

def MixedRowMatrix (p : E3 𝕜 n r) : Mx n 𝕜 := fun a c => if a.val < r then LowerTriangularBlockExtension p.1 a c else RotatedFirstRowMatrix r p.2 a c

theorem continuous_mixedRowMatrix : Continuous (MixedRowMatrix : E3 𝕜 n r → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun c => ?_
  unfold MixedRowMatrix
  by_cases h : a.val < r
  · simp only [if_pos h]
    exact ((continuous_apply c).comp ((continuous_apply a).comp continuous_leftMatrix)).comp continuous_fst
  · simp only [if_neg h]
    exact ((continuous_apply c).comp ((continuous_apply a).comp (continuous_rotatedFirstRowMatrix r))).comp continuous_snd

theorem mixedRowMatrix_eq_zero_of_lt (p : E3 𝕜 n r) (a c : Fin n) (h : a < c) : MixedRowMatrix p a c = 0 := by
  unfold MixedRowMatrix; split_ifs
  · exact AL_apply_eq_zero_of_lt _ a c h
  · exact Av_apply_eq_zero_of_lt _ _ a c h

theorem mixedRowMatrix_eq_mul (h : r + 1 < n) (p : E3 𝕜 n r) : of (MixedRowMatrix p) = of (LowerTriangularBlockExtension p.1 : Mx n 𝕜) * of (RotatedFirstRowMatrix r p.2) := by
  ext a c
  rw [mul_apply]
  simp only [of_apply]
  unfold MixedRowMatrix
  by_cases ha : a.val < r
  · rw [if_pos ha, Finset.sum_eq_single c]
    · by_cases hc : c.val < r
      · rw [Av_apply_of_ne_last_row r p.2 c c (by omega), if_pos rfl, mul_one]
      · rw [AL_apply_of_le_col _ a c (not_lt.1 hc), if_neg (fun e : a = c => hc (e ▸ ha)), zero_mul]
    · intro k _ hk
      by_cases hk' : k.val < r
      · rw [Av_apply_of_ne_last_row r p.2 k c (by omega), if_neg hk, mul_zero]
      · rw [AL_apply_of_le_col _ a k (not_lt.1 hk'), if_neg (fun e : a = k => hk' (e ▸ ha)), zero_mul]
    · simp
  · rw [if_neg ha, Finset.sum_eq_single a]
    · rw [AL_apply_of_le_row _ a a (not_lt.1 ha), if_pos rfl, one_mul]
    · intro k _ hk
      rw [AL_apply_of_le_row _ a k (not_lt.1 ha), if_neg (Ne.symm hk), zero_mul]
    · simp

def S3 (𝕜 : Type) [RCLike 𝕜] (n r : ℕ) : Set (E3 𝕜 n r) := {p | p.1 ∈ NonzeroDiagonalSet r ∧ p.2.1 ≠ 0}

theorem S3_open : IsOpen (S3 𝕜 n r) :=
  (isOpen_nonzeroDiagonal.preimage continuous_fst).inter (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)

theorem isUnit_mixedRowMatrix (h : r + 1 < n) (p : E3 𝕜 n r) (hp : p ∈ S3 𝕜 n r) : IsUnit (of (MixedRowMatrix p)) := by
  rw [mixedRowMatrix_eq_mul h]; exact (isUnit_AL p.1 hp.1).mul (isUnit_Av_and_prod_diag_eq r (by omega) p.2 hp.2).1

theorem gm_mixedRowMatrix_eq_mul (h : r + 1 < n) (p : E3 𝕜 n r) (hp : p ∈ S3 𝕜 n r) : gm (MixedRowMatrix p) = gm (LowerTriangularBlockExtension p.1 : Mx n 𝕜) * gm (RotatedFirstRowMatrix r p.2) := by
  apply Units.ext
  rw [Units.val_mul, gm_val' _ (isUnit_mixedRowMatrix h p hp), gm_val' _ (isUnit_AL p.1 hp.1), gm_val' _ (isUnit_Av_and_prod_diag_eq r (by omega) p.2 hp.2).1, mixedRowMatrix_eq_mul h]

theorem hd_mixedRowMatrix_eq_prod_max (h : r + 1 < n) (p : E3 𝕜 n r) (hp : p ∈ S3 𝕜 n r) :
    hd (MixedRowMatrix p) = (∏ i : Fin r, max ‖p.1 (dgT i)‖ ‖p.1 (dgT i)‖⁻¹) * max ‖p.2.1‖ ‖p.2.1‖⁻¹ := by
  rw [← hd_AL_eq_prod (n := n) (by omega) p.1, ← (isUnit_Av_and_prod_diag_eq r (by omega) p.2 hp.2).2]
  unfold hd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold MixedRowMatrix
  by_cases hi : i.val < r
  · rw [if_pos hi, Av_apply_of_ne_last_row r p.2 i i (by omega), if_pos rfl]; simp
  · rw [if_neg hi, AL_apply_of_le_row _ i i (not_lt.1 hi), if_pos rfl]; simp

theorem lq_gm_mixedRowMatrix (h : r + 1 < n) (p : E3 𝕜 n r) (hp : p ∈ S3 𝕜 n r) : IsLowerTriangularBlockSum (gm (MixedRowMatrix p) : GL (Fin n) 𝕜) := by
  have hv := gm_val (MixedRowMatrix p) (isUnit_mixedRowMatrix h p hp)
  refine ⟨fun a c hac => by rw [hv]; exact mixedRowMatrix_eq_zero_of_lt p a c hac, ⟨r, by omega⟩, fun a => ?_, fun c => ?_, fun a c h1 h2 => ?_⟩
  · rw [hv]; unfold MixedRowMatrix
    by_cases ha : a.val < r
    · rw [if_pos ha]; exact AL_apply_of_le_col _ _ _ le_rfl
    · rw [if_neg ha]
      by_cases hl : a.val + 1 = n
      · rw [Av_last_row_eq_zero_of_le r p.2 a _ hl le_rfl (by omega), if_neg]
        intro e; rw [e] at hl; simp only at hl; omega
      · rw [Av_apply_of_ne_last_row r p.2 a _ hl]
  · rw [hv]; unfold MixedRowMatrix
    rw [if_neg (by simp), Av_apply_of_ne_last_row r p.2 _ c (by show r + 1 ≠ n; omega)]
  · have h1' : c.val < r := h1
    have h2' : r < a.val := h2
    rw [hv]; unfold MixedRowMatrix
    rw [if_neg (by omega)]
    by_cases hl : a.val + 1 = n
    · exact Av_last_row_eq_zero_of_le r p.2 a c hl (by omega) (by omega)
    · rw [Av_apply_of_ne_last_row r p.2 a c hl, if_neg]
      intro e; rw [e] at h2'; omega

theorem norm_le_norm_mixedRowMatrix (h : r + 1 < n) (p : E3 𝕜 n r) : ‖p‖ ≤ ‖MixedRowMatrix p‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_)
    (max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_))
  · have : p.1 q = MixedRowMatrix p (Fin.castLE (by omega) q.1.2) (Fin.castLE (by omega) q.1.1) := by
      unfold MixedRowMatrix; rw [if_pos (by exact q.1.2.isLt)]; unfold LowerTriangularBlockExtension; rw [dif_pos ⟨q.1.2.isLt, q.1.1.isLt⟩]; exact (tri_le p.1 q).symm
    rw [this]; exact ent _ _ _
  · have : p.2.1 = MixedRowMatrix p ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      unfold MixedRowMatrix; rw [if_neg (by show ¬ n - 1 < r; omega), Av_apply_last_last r p.2 (by omega)]
    rw [this]; exact ent _ _ _
  · have : p.2.2 i = MixedRowMatrix p ⟨n - 1, by omega⟩ ⟨i.val + r + 1, by have := i.isLt; omega⟩ := by
      unfold MixedRowMatrix; rw [if_neg (by show ¬ n - 1 < r; omega), Av_last_row_apply r p.2 (by omega)]
    rw [this]; exact ent _ _ _

end GeneralLinearForms.Proofs₂.TriangularMixedIntegrability
