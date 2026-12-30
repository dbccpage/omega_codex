import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.DiagonalKernelBound

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem tri_cont (x y : Fin r) : Continuous fun b : Tri r → 𝕜 => tri b x y := by
  unfold tri
  by_cases h : x ≤ y
  · simp only [of_apply, dif_pos h]; exact continuous_apply _
  · simp only [of_apply, dif_neg h]; exact continuous_const

theorem tri_gt (b : Tri r → 𝕜) (x y : Fin r) (h : y < x) : tri b x y = 0 := by
  unfold tri; simp only [of_apply]; rw [dif_neg (not_le.2 h)]
theorem tri_apply_diag (b : Tri r → 𝕜) (x : Fin r) : tri b x x = b (dgT x) := by
  unfold tri dgT; simp only [of_apply]; rw [dif_pos le_rfl]
theorem tri_le (b : Tri r → 𝕜) (q : Tri r) : tri b q.1.1 q.1.2 = b q := by
  unfold tri; simp only [of_apply]; rw [dif_pos q.2]

def LowerTriangularMatrix (b : Tri r → 𝕜) : Mx r 𝕜 := fun a c => tri b c a
theorem lowerTriangular_eq_gm (b : Tri r → 𝕜) : lw b = gm (LowerTriangularMatrix b) := rfl
theorem Lm_unit (b : Tri r → 𝕜) (hb : b ∈ NonzeroDiagonalSet r) : IsUnit (of (LowerTriangularMatrix b)) :=
  unit_low _ (fun a c h => tri_gt b c a h) fun i => by show tri b i i ≠ 0; rw [tri_apply_diag]; exact hb i

def LowerTriangularBlockExtension (b : Tri r → 𝕜) : Mx n 𝕜 := fun a c => if e : a.val < r ∧ c.val < r then tri b ⟨c, e.2⟩ ⟨a, e.1⟩ else if a = c then 1 else 0

theorem continuous_leftMatrix : Continuous (LowerTriangularBlockExtension : (Tri r → 𝕜) → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun c => ?_
  unfold LowerTriangularBlockExtension
  by_cases e : a.val < r ∧ c.val < r
  · simp only [dif_pos e]; exact tri_cont _ _
  · simp only [dif_neg e]; exact continuous_const

theorem AL_apply_eq_zero_of_lt (b : Tri r → 𝕜) (a c : Fin n) (h : a < c) : (LowerTriangularBlockExtension b : Mx n 𝕜) a c = 0 := by
  unfold LowerTriangularBlockExtension
  split_ifs with e e'
  · exact tri_gt b _ _ h
  · exact absurd e' (ne_of_lt h)
  · rfl

theorem AL_apply_diag (b : Tri r → 𝕜) (i : Fin n) : (LowerTriangularBlockExtension b : Mx n 𝕜) i i = if e : i.val < r then b (dgT ⟨i, e⟩) else 1 := by
  unfold LowerTriangularBlockExtension
  by_cases e : i.val < r
  · rw [dif_pos ⟨e, e⟩, dif_pos e, tri_apply_diag]
  · rw [dif_neg (fun h => e h.1), dif_neg e, if_pos rfl]

theorem isUnit_AL (b : Tri r → 𝕜) (hb : b ∈ NonzeroDiagonalSet r) : IsUnit (of (LowerTriangularBlockExtension b : Mx n 𝕜)) :=
  unit_low _ (AL_apply_eq_zero_of_lt b) fun i => by rw [AL_apply_diag]; split_ifs with e; exacts [hb _, one_ne_zero]

theorem hd_AL_eq_prod (h : r ≤ n) (b : Tri r → 𝕜) : hd (LowerTriangularBlockExtension b : Mx n 𝕜) = ∏ i : Fin r, max ‖b (dgT i)‖ ‖b (dgT i)‖⁻¹ := by
  unfold hd
  rw [prod_castLE h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [AL_apply_diag, dif_pos (by exact i.isLt)]; rfl
  · intro i hi; rw [AL_apply_diag, dif_neg (not_lt.2 hi)]; simp

theorem up_lw_eq_gm_AL (h : r ≤ n) (b : Tri r → 𝕜) (hb : b ∈ NonzeroDiagonalSet r) : (up h (lw b) : GL (Fin n) 𝕜) = gm (LowerTriangularBlockExtension b) := by
  apply Units.ext
  rw [gm_val' _ (isUnit_AL b hb)]
  ext a c
  rw [GeneralLinearForms.Proofs₂.MatrixBlockEmbedding.up_entry, lowerTriangular_eq_gm]
  simp only [gm_val _ (Lm_unit b hb)]
  rfl

theorem lq_gm_AL (h : r < n) (b : Tri r → 𝕜) (hb : b ∈ NonzeroDiagonalSet r) : IsLowerTriangularBlockSum (gm (LowerTriangularBlockExtension b) : GL (Fin n) 𝕜) := by
  have hv := gm_val (LowerTriangularBlockExtension b : Mx n 𝕜) (isUnit_AL b hb)
  refine ⟨fun a c hac => by rw [hv]; exact AL_apply_eq_zero_of_lt b a c hac, ⟨n - 1, by omega⟩, fun a => ?_, fun c => ?_, fun a c _ h2 => ?_⟩
  · rw [hv]; unfold LowerTriangularBlockExtension; rw [dif_neg (fun e => by have := e.2; simp only at this; omega)]
  · rw [hv]; unfold LowerTriangularBlockExtension; rw [dif_neg (fun e => by have := e.1; simp only at this; omega)]
  · exfalso; have : n - 1 < a.val := h2; have := a.isLt; omega

theorem norm_le_norm_AL (h : r ≤ n) (b : Tri r → 𝕜) : ‖b‖ ≤ ‖(LowerTriangularBlockExtension b : Mx n 𝕜)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_
  have : b q = (LowerTriangularBlockExtension b : Mx n 𝕜) (Fin.castLE h q.1.2) (Fin.castLE h q.1.1) := by
    unfold LowerTriangularBlockExtension; rw [dif_pos ⟨q.1.2.isLt, q.1.1.isLt⟩]; exact (tri_le b q).symm
  rw [this]; exact ent _ _ _

end GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
