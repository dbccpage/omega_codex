import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.Kernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FunctionalEquationExponent

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.Arcs (intAt muAt IsLocal pol Mv ft zl yl IsLocalZetaExpansion InClass ordAt s_haar)
open GeneralLinearForms.Arcs.LocalZetaIntegralTheory (uk isStep_localZetaCoeff hasSum_localZetaCoeff)
open RamanujanBound.Change (IsStep localAdditiveCharacter₂ SelfDual)
variable {r n : ℕ} {v : Pl ℚ}

theorem mass_le (m D : ℕ) {e : ℤ} (he : e ≤ D) : ∫ x, ‖uk (LastRowIndicator (r := r) v m) e x‖ ∂muAt (r + 1) v ≤ 2 ^ (r + 1) * (q v ^ D) ^ (r + 1) := by
  have := q0 v
  let F : Mv (r + 1) v → ℝ≥0∞ := (Metric.closedBall 0 1).indicator fun _ => .ofReal ((q v ^ D) ^ (r + 1))
  rw [integral_norm_eq_lintegral_enorm (step_row m e).1.continuous.measurable.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (lintegral_mono fun x => ?_) ((s_haar.le (r + 1) v F).trans_eq ?_))
  · unfold uk LastRowIndicator
    split_ifs with h h'
    · have h1 := Arcs.LocalHaarMeasure.norm_det_le _ h'.1
      simp only [F]
      rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 (h'.1 i))),
        ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (b := 1) ?_ ?_)
      · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_one (norm_nonneg _) h1 (by push_cast; linarith [r.cast_nonneg (α := ℝ)])
      · rw [← mul_pow, norm_det, show ordDet x = e from h, ← zpow_natCast (q v), ← zpow_add₀ this.ne']
        exact one_le_pow₀ (one_le_zpow₀ (q1 v).le (by omega))
    · simp
    · simp
  · simp only [F]
    rw [lintegral_indicator_const measurableSet_closedBall, Arcs.FinitePlaceFourierBounds.vol_ball, mul_one, ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_pow]

theorem exists_norm (v : Pl ℚ) (m : ℕ) : ∃ t : v.adicCompletion ℚ, ‖t‖ * q v ^ m = 1 := by
  obtain ⟨⟨ϖ, hϖ⟩, -⟩ := s_Ve_uniformiserAndDetCompatibility ℚ 1 v
  have := (((adelic_analysis_basis_statement ℚ).nrm v ϖ.val).2.1 1).1 hϖ
  exact ⟨ϖ.val ^ m, by rw [norm_pow, ← mul_pow, this, _root_.zpow_neg, zpow_one, inv_mul_cancel₀ (q0 v).ne', one_pow]⟩

theorem norm_fourier_lastRowIndicator_le (m : ℕ) (y : Mv (r + 1) v) : ‖ft (LastRowIndicator v m) y‖ ≤ 1 := by
  have i : Integrable ((Metric.closedBall (0 : Mv (r + 1) v) 1).indicator (1 : Mv (r + 1) v → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (by simp [Arcs.FinitePlaceFourierBounds.vol_ball]))
  refine (norm_integral_le_of_norm_le i (.of_forall fun x => by simpa using ps_le m x)).trans ?_
  rw [integral_indicator_one measurableSet_closedBall, Measure.real, Arcs.FinitePlaceFourierBounds.vol_ball]; simp

theorem fourier_lastRowIndicator_support (sd : SelfDual (localAdditiveCharacter₂ 1 v)) {m : ℕ} {y : Mv (r + 1) v} (h : ft (LastRowIndicator v m) y ≠ 0) {t : v.adicCompletion ℚ} (ht : ‖t‖ * q v ^ m = 1) (i j) :
    ‖t * y i j‖ ≤ 1 := by
  refine (sd _).1 fun u hu => ?_
  let d : Mv (r + 1) v := Pi.single j (Pi.single i (-(u * t)))
  have hd : ∀ a b, ‖d a b‖ * q v ^ m ≤ 1 := fun a b => by
    have : ‖d a b‖ ≤ ‖t‖ := by
      refine ((norm_le_pi_norm (d a) b).trans (norm_le_pi_norm _ a)).trans ?_
      simp only [d, Pi.norm_single, norm_neg, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hu
    exact (mul_le_mul_of_nonneg_right this (pow_pos (q0 v) m).le).trans_eq ht
  have e : ft (LastRowIndicator v m) y = localAdditiveCharacter₂ (1 : ℚ) v (u * (t * y i j)) * ft (LastRowIndicator v m) y := by
    rw [ft, ← integral_const_mul, ← integral_add_right_eq_self _ d]
    congr 1; ext x
    have e2 : (of d * of y).trace = -(u * t) * y i j := by
      simp [trace, mul_apply, d, Pi.single_apply, ite_apply]
    simp only [ps_add x hd, Arcs.FinitePlaceFourierBounds.psi_eq]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul, ← of_add_of, add_mul, trace_add, e2]
    congr 2; ring
  exact (mul_eq_right₀ h).1 e.symm

theorem far (sd : SelfDual (localAdditiveCharacter₂ 1 v)) (m : ℕ) {f : Fn (r + 1)} {A : ℝ} (hf : ∀ g, ‖f g‖ ≤ A) : ∃ C ≥ (0 : ℝ), ∀ X : ℂ, X ≠ 0 → ‖X‖ * q v ^ (r + 1) ≤ 1 →
    ∀ g, ‖zl (-1) (ft (LastRowIndicator v m)) X f g‖ ≤ C * ‖X‖⁻¹ ^ (m * (r + 1)) := by
  obtain ⟨t, ht⟩ := exists_norm v m
  have hq0 := q0 v
  have hq := q1 v
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hf 1)
  refine ⟨2 ^ (r + 1) * volume.real (Metric.closedBall (0 : Mv (r + 1) v) (q v ^ m)) * A, by positivity, fun X X0 hX g => ?_⟩
  have nX := norm_pos_iff.2 X0
  refine (Arcs.FinitePlaceFourierBounds.zl_le_mul_volume_closedBall s_haar (-1) _ X f A 0 (‖X‖⁻¹ ^ (m * (r + 1))) (q v ^ m) 0 hf le_rfl (by positivity) (norm_fourier_lastRowIndicator_le m) (fun x hx => .inr ⟨?_, ?_⟩) g).trans_eq (by ring)
  · rw [sub_zero]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := mul_le_mul_of_nonneg_left (fourier_lastRowIndicator_support sd hx ht i j) (pow_pos hq0 m).le
    rwa [norm_mul, ← mul_assoc, mul_comm (q v ^ m), ht, one_mul, mul_one] at this
  · have h1 := Arcs.LocalHaarMeasure.norm_det_le (t • x.1) (fourier_lastRowIndicator_support sd hx ht)
    have h2 : -((m * (r + 1) : ℕ) : ℤ) ≤ ordDet x := by
      rw [det_smul, norm_mul, norm_pow, Fintype.card_fin, eq_inv_of_mul_eq_one_left ht, norm_det, inv_pow, ← pow_mul, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hq0.ne',
        zpow_le_one_iff_right₀ hq] at h1
      omega
    set a : ℝ := ‖X‖ * q v ^ (((r : ℝ) + 2) / 2) with ha
    have a0 : ‖X‖ ≤ a := le_mul_of_one_le_right nX.le (Real.one_le_rpow hq.le (by positivity))
    have a1 : a ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hX
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; linarith [r.cast_nonneg (α := ℝ)])
    have h3 : a ^ ordDet x ≤ ‖X‖⁻¹ ^ (m * (r + 1)) := by
      refine (zpow_le_zpow_right_of_le_one₀ (nX.trans_le a0) a1 h2).trans ?_
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; gcongr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (by positivity))
    rw [norm_zpow, norm_det, ha, mul_zpow, show ordAt x.1.det = ordDet x from rfl]
    generalize ordDet x = l
    rw [← Real.rpow_intCast (q v), ← Real.rpow_intCast (q v ^ _), ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le,
      mul_assoc, ← Real.rpow_add hq0]
    congr 2; push_cast; ring

theorem high (s : Finset ℤ) (a : ℤ → ℂ) (D : ℕ) {R B : ℝ} (hR : 0 < R) (h : ∀ X : ℂ, R ≤ ‖X‖ → ‖∑ e ∈ s, X ^ e * a e‖ ≤ B * ‖X‖ ^ D) : ∀ e ∈ s, (D : ℤ) < e → a e = 0 := by
  intro e he hD
  have := Arcs.FinitePlaceFourierBounds.neg_coeff (s.image (D - ·)) (fun e => a (D - e)) R⁻¹ B (inv_pos.2 hR) (fun X X0 hX => ?_) (D - e) (Finset.mem_image_of_mem _ he) (by omega)
  · simpa using this
  have nX := norm_pos_iff.2 X0
  have h1 := h X⁻¹ (by rw [norm_inv]; exact le_inv_of_le_inv₀ nX hX)
  rw [Finset.sum_image fun _ _ _ _ e => sub_right_injective e]
  have : ∑ e ∈ s, X ^ (D - e) * a (D - (D - e)) = X ^ D * ∑ e ∈ s, X⁻¹ ^ e * a e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sub_sub_cancel, zpow_sub₀ X0, zpow_natCast, _root_.inv_zpow, div_eq_mul_inv, mul_assoc]
  rw [this, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  rw [norm_inv, inv_pow]; field_simp

theorem loc_data (v : Pl ℚ) {α} {φ : Fn (r + 1)} (h : InClass α φ) (h0 : φ ≠ 0) : ∃ β g, IsLocal v α β g ∧ ∃ C ≥ (0 : ℝ), ∀ X : ℂ, 1 ≤ ‖X‖ → ‖g X‖ ≤ C * ‖X‖ ^ (r + 1) := by
  obtain ⟨hc, β, ei, rt, hl⟩ := Arcs.t_local (r + 1) r.succ_pos α φ h h0
  obtain ⟨g, L⟩ := hl v
  have cl := Arcs.LocalZetaIntegralTheory.cl_of r.succ_pos h hc h h0
  obtain ⟨μ, hμ⟩ := (s_GodementJacquet_St_lcF ℚ v).2.1
  obtain ⟨ψ, t, cψ, ht⟩ := s_LocalZetaFunction_St_gs1 ℚ v μ ⟨r + 1, r.succ_pos, φ, hc⟩ φ cl
  have gs := s_LocalZetaFunction_St_gs2 ℚ v μ ⟨r + 1, r.succ_pos, φ, hc⟩ ψ t cψ ht
  obtain ⟨⟨ϖ, hϖ⟩, -⟩ := s_Ve_uniformiserAndDetCompatibility ℚ 1 v
  obtain ⟨a, o, -⟩ := order_bounds_level ℚ v μ ⟨r + 1, r.succ_pos, φ, hc⟩ t ϖ ei gs hϖ
  obtain ⟨c, δ, c0, sh⟩ := L.shape
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hδ := Arcs.BoundAtInfinity.delta (f := ⟨r + 1, r.succ_pos, φ, hc⟩) cl h hy L (rt v).1 c0 sh gs o
  have cd := L.roots.1
  refine ⟨_, g, L, ‖c‖ * Real.exp (((β v).map conj).card * 1), by positivity, fun X hX => ?_⟩
  have X0 : X ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [sh X X0, norm_mul, norm_mul, norm_zpow, mul_right_comm, ← zpow_natCast]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Arcs.FinitePlaceFourierBounds.pol_le _ _ 1 fun z' hz' => ?_) (norm_nonneg _)) (zpow_le_zpow_right₀ hX (by omega)) (by positivity) (by positivity)
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hz'
  have q := Arcs.FinitePlaceFourierBounds.two_le v
  have h1 := L.roots.2 z hz
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_conj, Complex.norm_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact le_trans (by nlinarith [sq_nonneg (‖z‖ - 1)]) (le_mul_of_one_le_right (by positivity) hX)

theorem van (sd : SelfDual (localAdditiveCharacter₂ 1 v)) (m : ℕ) {α β g} {φ : Fn (r + 1)} (h : InClass α φ) (bc : Bc φ) (L : IsLocal v α β g) {C : ℝ} (C0 : 0 ≤ C)
    (hg : ∀ X : ℂ, 1 ≤ ‖X‖ → ‖g X‖ ≤ C * ‖X‖ ^ (r + 1)) (e : ℤ) (he : (((m + 1) * (r + 1) : ℕ) : ℤ) < e) :
    dl β.toList (fun e => convolutionAt v (uk (LastRowIndicator v m) e) φ) e = 0 := by
  funext x₀
  obtain ⟨A, hA⟩ := bc.bdd
  have hq0 := q0 v
  have hq := q1 v
  have hY : IsLocalZetaExpansion β (LastRowIndicator v m) φ (Classical.epsilon (IsLocalZetaExpansion β (LastRowIndicator v m) φ)) := Classical.epsilon_spec ((L.poly _ φ (step_ps m) h).imp fun _ h => h.1)
  have ey : ∀ X, yl β (LastRowIndicator v m) X φ x₀ = ∑ e ∈ (Classical.epsilon (IsLocalZetaExpansion β (LastRowIndicator v m) φ)).support, X ^ e * Classical.epsilon (IsLocalZetaExpansion β (LastRowIndicator v m) φ) e x₀ :=
    fun X => by simp [yl, Finsupp.sum]
  have eq := L.equation (LastRowIndicator v m) φ
  generalize Classical.epsilon (IsLocalZetaExpansion β (LastRowIndicator v m) φ) = Y at hY ey
  obtain ⟨b, hb⟩ := Y.support.bddBelow
  have k1 := laurent_coeff_eq_zero_of_hasSum_zero (t := fun e => dl β.toList (fun e => convolutionAt v (uk (LastRowIndicator v m) e) φ x₀) e - Y e x₀) (e₀ := min b 0 - 1) (fun e he => by
    have : Y e = 0 := by
      by_contra c
      have := hb (Finsupp.mem_support_iff.2 c)
      omega
    rw [recurrenceOperator_eq_zero_of_neg _ (fun e he => by simp [uk_Ps_of_neg m he, convolutionAt, s_haar.int]) e (by omega), this]; simp) (inv_pos.2 (pow_pos hq0 (r + 1))) fun X X0 hX => by
    have hX' : ‖X‖ * q v ^ (r + 1) ≤ 1 := by rwa [← le_div_iff₀ (by positivity), one_div]
    have s1 := hasSum_recurrenceOperator β.toList X0 (hasSum_localZetaCoeff s_haar r.succ_pos (step_ps m) X0 hX' (F := fun x => φ (x₀ * finitePlaceEmbedding v x))
      (bc.cont.comp (continuous_const.mul RamanujanBound.Cusp.continuous_matrixAt)) fun x => hA _)
    have s2 : HasSum (fun e : ℤ => X ^ e * Y e x₀) (∑ e ∈ Y.support, X ^ e * Y e x₀) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [Finsupp.notMem_support_iff.1 he]
    have s3 := congrFun (hY X X0 hX') x₀
    simp only [mul_sub]
    have aux : ∀ {f : ℤ → ℂ} {a b : ℂ}, HasSum f (a - b) → a = b → HasSum f 0 := fun h e => by rwa [e, sub_self] at h
    refine aux (s1.sub s2) ?_
    rw [Multiset.prod_map_toList]
    simp only [zl, Finsupp.sum, pol, Pi.smul_apply, smul_eq_mul, zpow_one, Finset.sum_apply] at s3
    exact s3
  have k2 := congrFun k1 e
  rw [Pi.zero_apply, sub_eq_zero] at k2
  rw [recurrenceOperator_apply, k2, Pi.zero_apply]
  by_contra c
  obtain ⟨C', C0', hC'⟩ := far sd m hA
  refine c (high Y.support (fun e => Y e x₀) _ (B := C * C' * q v ^ (m * (r + 1))) (pow_pos hq0 (r + 1)) (fun X hX => ?_) e (Finsupp.mem_support_iff.2 fun e => c (by simp [e])) he)
  have X1 : 1 ≤ ‖X‖ := (one_le_pow₀ hq.le).trans hX
  have nq : ‖((GaussianFoundations.Ideles.pnorm v : ℂ) * X)⁻¹‖ = (q v * ‖X‖)⁻¹ := by rw [norm_inv, norm_mul, Complex.norm_natCast]; rfl
  have := hC' ((GaussianFoundations.Ideles.pnorm v : ℂ) * X)⁻¹ (norm_pos_iff.1 (by rw [nq]; positivity)) (by
    rw [nq, ← div_eq_inv_mul, div_le_one (by positivity)]; nlinarith) x₀
  rw [← ey, eq X (step_ps m) h hX, Pi.smul_apply, smul_eq_mul, norm_mul]
  refine (mul_le_mul (hg X X1) this (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [nq, inv_inv]; ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open Row GeneralLinearForms RamanujanSelberg
open GeneralLinearForms.Arcs.LocalZetaIntegralTheory (uk)

theorem s_rowNorm (L : St_local) (H : HilbertPeterssonConvolutionStatement) (Cl : St_class) : St_rowNorm := by
  intro r _ v
  have hq0 := q0 v
  have hq := q1 v
  set θ : ℝ := q v ^ (-(1 / 6) : ℝ) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  have t1 : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  set B : ℝ := (1 - θ)⁻¹ ^ (r + 1) * ((q v + 1) ^ (r + 1) * 2 ^ (r + 1)) with hB
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t1) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ one_le_two))
  refine ⟨Real.log (B * q v ^ (2 * (r + 1) * (r + 1))), fun m hm j σ φ h => ?_⟩
  have A := (Cl (r + 1) (by omega)).1 σ
  have Hn := H (r + 1) (by omega)
  obtain ⟨T, T0⟩ := tri Hn A
  have n0 : 0 ≤ nrm φ := Real.sqrt_nonneg _
  by_cases h0 : φ = 0
  · have : convolutionAt v (rowKer v m j) φ = 0 := by funext g; simp [h0, convolutionAt, Arcs.s_haar.int]
    rw [this, T0.2]; positivity
  have ic := (A.arcs φ).1.1 h
  obtain ⟨β, g, Lc, C, C0, hg⟩ := loc_data v ic h0
  have mem : ∀ e : ℤ, σ.Has (convolutionAt v (uk (LastRowIndicator v m) e) φ) := fun e => (A.keep φ h).2.2.2 v _ (step_row m e)
  have rt : ∀ z ∈ β.toList, ‖z‖ ^ 2 < q v := fun z hz => Lc.roots.2 z (Multiset.mem_toList.1 hz)
  have len : β.toList.length ≤ r + 1 := by rw [Multiset.length_toList]; exact Lc.roots.1
  have ρ1 : 1 ≤ q v ^ (2 / 3 : ℝ) := Real.one_le_rpow hq.le (by norm_num)
  have up := recurrenceOperator_norm_le T β.toList mem (Q := q v) (D := ((m + 1) * (r + 1) : ℕ)) (M := 2 ^ (r + 1) * (q v ^ ((m + 1) * (r + 1))) ^ (r + 1) * nrm φ) (by positivity) hq0.le
    (fun z hz => by nlinarith [rt z hz, norm_nonneg z]) fun e he => by
      have := (Arcs.s_haar.haar (r + 1) v).1
      exact ((Hn.op _ _ _ (Hn.opAt v _ ((step_row m e).1.continuous.integrable_of_hasCompactSupport (step_row m e).2))).nrm_le φ h.toFa).trans
        (mul_le_mul_of_nonneg_right (mass_le m _ he) n0)
  have down := norm_le_of_norm_dl_le_geometric T β.toList mem (fun e he => by funext g; simp [uk_Ps_of_neg m he, convolutionAt, Arcs.s_haar.int]) (θ := θ) (ρ := q v ^ (2 / 3 : ℝ))
    (B := (q v + 1) ^ β.toList.length * (2 ^ (r + 1) * (q v ^ ((m + 1) * (r + 1))) ^ (r + 1) * nrm φ)) (by positivity) (by positivity) θ0.le θ1
    (fun z hz => by
      rw [hθ, ← Real.rpow_add hq0, show (-(1 / 6) + 2 / 3 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (rt z hz).le)
    (fun i => by
      rcases le_or_gt (i : ℤ) ((m + 1) * (r + 1) : ℕ) with c | c
      · exact (up i c).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ρ1))
      · rw [van (L.self v) m ic h.toBc Lc C0 hg i c, T0.2]; positivity) j
  rw [rowKer_eq]
  refine down.trans ?_
  rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity), ← Real.rpow_mul_natCast hq0.le, show (2 / 3 * j : ℝ) = 2 * j / 3 by ring, mul_pow, ← pow_mul, ← pow_mul]
  have b1 : (1 - θ)⁻¹ ^ β.toList.length * ((q v + 1) ^ β.toList.length * 2 ^ (r + 1)) ≤ B ^ m :=
    le_trans (by rw [hB]; gcongr; linarith) (le_self_pow₀ B1 (by omega))
  have b2 : q v ^ ((m + 1) * (r + 1) * (r + 1)) ≤ q v ^ (2 * (r + 1) * (r + 1) * m) := pow_le_pow_right₀ hq.le (by
    rw [mul_assoc, mul_assoc 2]; generalize (r + 1) * (r + 1) = w; nlinarith)
  calc _ = (1 - θ)⁻¹ ^ β.toList.length * ((q v + 1) ^ β.toList.length * 2 ^ (r + 1)) * q v ^ ((m + 1) * (r + 1) * (r + 1)) * q v ^ (2 * j / 3 : ℝ) * nrm φ := by ring
    _ ≤ _ := by gcongr

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
