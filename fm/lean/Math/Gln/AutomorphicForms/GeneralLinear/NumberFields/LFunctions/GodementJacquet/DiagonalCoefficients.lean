import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.EpsilonFactors₂.Loc

namespace Diag
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem refl (s : ℂ) : conj (1 / (q v * qs v s)) = qs v (1 - conj s) := by
  have : qs v (1 - s) = 1 / (q v * qs v s) := by
    rw [eq_div_iff (mul_ne_zero (q0 v) (residueCpow_ne_zero s)), qs, qs, mul_left_comm, ← cpow_add _ _ (q0 v), show -(1 - s) + -s = -1 by ring, cpow_neg_one, mul_inv_cancel₀ (q0 v)]
  rw [← this, ← residueCpow_conj, map_sub, map_one]
theorem mid : 1 - conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]; ring
theorem norm_qs_half_sq (v : Pl K) : ‖qs v (1 / 2)‖ ^ 2 = (q v)⁻¹ := by
  have h := congrArg norm (refl (v := v) (1 / 2))
  have := norm_pos_iff.2 (residueCpow_ne_zero (v := v) (1 / 2))
  have := one_pos.trans (q1 v)
  rw [mid, norm_conj, norm_div, norm_mul, norm_one, norm_real, Real.norm_of_nonneg this.le] at h
  field_simp at h ⊢
  linarith
theorem evP (β : Multiset ℂ) (z : ℂ) : (eulerPolynomial₃ β).eval z = eulerFactorPolynomial β z := by simp [eulerPolynomial₃, eulerFactorPolynomial, eval_multiset_prod]
theorem eul_mid (L : LaurentRingRules v) {β} (h : SmallRoots v β) : eulerFactorPolynomial β (qs v (1 / 2)) ≠ 0 := fun e => by
  obtain ⟨A, -, B, -, h⟩ := L.bezout β h
  have := h (1 / 2)
  rw [← conj_euler_residueCpow_reflect, mid, e] at this
  simp at this
theorem laurent_ne_zero_of_re_large (L : LaurentRingRules v) {F} (hF : F ∈ laurent v) {s₀} (h : F s₀ ≠ 0) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → F s ≠ 0 := by
  obtain ⟨N, P, hP⟩ := (L.mem F).1 hF
  obtain ⟨σ, hσ⟩ := far v (Q := P) fun e => mul_ne_zero (pow_ne_zero N (residueCpow_ne_zero s₀)) h (by rw [hP, e, eval_zero])
  exact ⟨σ, fun s hs e => hσ s hs (by rw [← hP, e, mul_zero])⟩
theorem ne {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) : ∃ x : V, x ≠ 0 := by
  by_contra! e
  exact bot_ne_top (α := Subrepresentation π) (SetLike.ext fun x => by rw [e x]; exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _))
theorem one_pos' (μ : Measure (v.adicCompletion K)) [h : μ.IsAddHaarMeasure] : 0 < μ.real {x | ‖x‖ ≤ 1} :=
  let ⟨D, hD⟩ := adelic_analysis_aux_one K; (s_LocalZetaFunction_ballIndicatorTransform K v 0 μ D 1 0 0 h hD one_ne_zero).1
theorem kpos (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] (D : (Ad K)ˣ) (n : ℕ) : 0 < overSelfDual μ D n :=
  pow_pos (mul_pos (one_pos' μ) (Real.sqrt_pos.2 (norm_pos_iff.2 (D.isUnit.map (pv v)).ne_zero))) _
theorem ballVolume_pos₂ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] (n : ℕ) {r : ℝ} (h : 0 < r) : 0 < ballVolume μ n r := pow_pos (mul_pos h (one_pos' μ)) _
end Diag
open Diag

theorem s_diagonal (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_laurent K) (h2 : St_series K) (h3 : St_quotient K) (h4 : St_fourier K) (h5 : St_model K)
    (h6 : St_coeffs K) (h8 : St_roots K) (h9 : St_factor K) : St_diagonal K := by
  intro f v V _ _ π i hπ μ _ j C D hC hD
  obtain ⟨hf, M⟩ := h5 f v V π i hπ
  have A := h6 f v V π i hπ
  have L := h1 v
  have sm := ((h8 v).2 f hf).1
  set β := Local.lr (FunctorialLifts₂.sat f) v
  have E0 := eul_mid L sm
  have d0 := norm_pos_iff.2 (D.isUnit.map (pv v)).ne_zero
  have lj : ∀ {m x}, IsSimpleVector v m (i x) → HasLevelAlong v (finitePlaceEmbedding v) (pv v m.val) (i x) := fun h => (s_LocalZetaFunction_levelIffLocalLevel K v _ _ _).1 h.1
  have main : ∀ x, x ≠ 0 → ∀ Φ ∈ TsF (v.adicCompletion K) f.n, ∀ F F', IsQuotient μ β Φ (coef f π i x x) F →
      IsQuotient μ β (ConjTransposeFourierTransform v μ Φ) (coef f π i x x) F' → ∀ s, (overSelfDual μ D f.n : ℂ) ^ 2 * F s = C * qs v s ^ j * conj (F' (1 - conj s)) := by
    intro x hx Φ hΦ F F' hF hF'
    obtain ⟨c, Pg, Qg, hG, hR, rel⟩ := hC
    obtain ⟨t, t0, -, ht⟩ := s_LocalZetaFunction_St_bit K v f.n Φ hΦ
    obtain ⟨S, m, md, lv, m1, mt, sp⟩ := M.level x t hx t0
    have m0 := (m.isUnit.map (pv v)).ne_zero
    have mp := norm_pos_iff.2 m0
    have Fo := h4 v μ f.n D _ hD m0 m1
    obtain ⟨i1, i2, -⟩ := congruence_indicator_is_test_function K v f.n μ _ m0 m1
    have hΦ' := ((s_LocalZetaFunction_St_loc2 K v f.n μ _ _ (chr hD) m0 m1).1 Φ hΦ).2.1
    have tcs : ∀ Ψ ∈ TsF (v.adicCompletion K) f.n, tc v μ Ψ (i x) = shell μ Ψ (coef f π i x x) := fun Ψ hΨ => _root_.funext fun e => by
      obtain ⟨x', e1, e2⟩ := A.shells μ x e Ψ hΨ
      rw [e2, e1, tc]
    obtain ⟨N, P, hP⟩ := (L.mem F).1 hF.1
    obtain ⟨N', P', hP'⟩ := (L.mem F').1 hF'.1
    have co := (Proofs₂.LocalFunctionalEquationCore.core numberFieldPlaces_residueCard_holds s_LocalZetaFunction_St_ball s_LocalZetaFunction_St_stR s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_St_cau
      s_LocalZetaFunction_St_pi s_LocalZetaFunction_St_gjA s_LocalZetaFunction_zerosPolesFromFunctionalEquations s_LocalZetaFunction_St_shift v μ f c (i x) S m _ _ _ _ (chr hD) (hπ.cl x hx) md lv m1 sp hG i1 i2
      (ballVolume_pos₂ μ f.n mp) (Fo.mean _ _ _ (lj sp)) (ballVolume_pos₂ μ f.n mp) (ballVolume_pos₂ μ f.n (div_pos d0 mp)) Fo.small Fo.large Pg Qg hR).2 Φ hΦ (ht _ mt) _ _ _ _
      (tcs Φ hΦ ▸ (h2 v μ f.n Φ hΦ _ (A.bounded x x)).rep β F N P hF hP) (tcs _ hΦ' ▸ (h2 v μ f.n _ hΦ' _ (A.bounded x x)).rep β F' N' P' hF' hP')
    have kk : ballVolume μ f.n (‖pv v D.val‖ / ‖pv v m.val‖) * ballVolume μ f.n ‖pv v m.val‖ = overSelfDual μ D f.n ^ 2 := by
      rw [ballVolume, ballVolume, overSelfDual, ← mul_pow, ← pow_mul, mul_comm _ 2, pow_mul _ 2, mul_pow _ _ 2, Real.sq_sqrt d0.le]
      congr 1; field_simp
    obtain ⟨σ, hσ⟩ := far v hR.1
    obtain ⟨σ', hσ'⟩ := laurent_ne_zero_of_re_large L (L.euler β).2 (s₀ := 1 / 2) (by rw [← conj_euler_residueCpow_reflect, mid]; exact (_root_.map_ne_zero _).2 E0)
    refine congrFun (L.same (max σ σ') (((overSelfDual μ D f.n : ℂ) ^ 2) • F) (Submodule.smul_mem _ _ hF.1) ((C • fun s => qs v s ^ j) * fun s => conj (F' (1 - conj s)))
      (L.mul _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) _ (L.bar _ (L.bar _ hF'.1).2).1) fun s hs => ?_)
    have e := co _ (residueCpow_ne_zero (v := v) s)
    rw [kk, Diag.refl, ← hP, ← hP', eval_mul, eval_mul, eval_X_pow, eval_X_pow, evP, evP, map_mul, map_mul, conj_euler_residueCpow_reflect, ofReal_pow] at e
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hσ s ((le_max_left _ _).trans_lt hs)) (hσ' s ((le_max_right _ _).trans_lt hs)))
      (mul_ne_zero (pow_ne_zero N (residueCpow_ne_zero (v := v) s)) ((_root_.map_ne_zero conj).2 (pow_ne_zero N' (residueCpow_ne_zero (v := v) (1 - conj s)))))) ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + qs v s ^ N * conj (qs v (1 - conj s) ^ N') * conj (F' (1 - conj s)) * rel _ (residueCpow_ne_zero (v := v) s)
  refine ⟨?_, main⟩
  obtain ⟨x, hx⟩ := ne hπ.irr
  obtain ⟨S, m, -, -, m1, -, sp⟩ := M.level x 1 hx one_ne_zero
  have m0 := (m.isUnit.map (pv v)).ne_zero
  obtain ⟨t1, t2⟩ := (h9.2 f v V π i hπ).test μ j C D _ x x hC hD m0 m1 hx (lj sp)
  have t3 := (((h3 v f.n).1 μ _ _ _ _ t2).smul (ballVolume μ f.n ‖pv v m.val‖)).2
  have t4 := (congrArg (IsQuotient μ β · _ _) (h4 v μ f.n D _ hD m0 m1).small).mpr t3
  have e := congrArg norm (main x hx _ (congruence_indicator_is_test_function K v f.n μ _ m0 m1).1 _ _ t1 t4 (1 / 2))
  obtain ⟨b, hb, -⟩ := A.form
  have p0 : 0 < ‖TranslatedInnerProduct (i x) (i x) 1‖ := norm_pos_iff.2 fun z => hx (b.definite x ((hb x x).trans z))
  have v0 := ballVolume_pos₂ μ f.n (norm_pos_iff.2 m0)
  have E1 := norm_pos_iff.2 E0
  have qp := zpow_pos (one_pos.trans (q1 v)) j
  have xj : (‖qs v (1 / 2)‖ ^ j) ^ 2 * q v ^ j = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm j, _root_.zpow_mul, zpow_natCast, norm_qs_half_sq, _root_.inv_zpow, inv_mul_cancel₀ qp.ne']
  simp only [mid, Pi.smul_apply, smul_eq_mul, ← conj_euler_residueCpow_reflect, norm_mul, norm_conj, norm_pow, norm_zpow, norm_real, Real.norm_eq_abs, sq_abs, abs_of_pos v0] at e
  refine mul_left_cancel₀ (mul_pos (mul_pos p0 v0) E1).ne' ?_
  linear_combination -(q v ^ j) * e - ‖TranslatedInnerProduct (i x) (i x) 1‖ * ballVolume μ f.n ‖pv v m.val‖ * ‖eulerFactorPolynomial β (qs v (1 / 2))‖ * ‖C‖ ^ 2 * xj

end GeneralLinearForms.GodementJacquetLocalFactors
