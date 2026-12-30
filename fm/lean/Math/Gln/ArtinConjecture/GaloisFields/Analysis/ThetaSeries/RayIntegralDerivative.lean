import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaSmoothness
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev ThetaParameterSpace (J : Type) := (J → J → ℂ) × (J → J → J → ℂ)

def UpdateZeroMap (j0 : J) : ThetaParameterSpace J →L[ℂ] ThetaParameterSpace J := LinearMap.toContinuousLinearMap
  { toFun := fun z => (z.1, Function.update z.2 j0 0)
    map_add' := fun a b => by
      ext i <;> simp only [Prod.fst_add, Prod.snd_add]
      by_cases h : i = j0
      · subst h; simp
      · simp [Function.update_of_ne h]
    map_smul' := fun c a => by
      ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      by_cases h : i = j0
      · subst h; simp
      · simp [Function.update_of_ne h] }

def SingleFstMap (j0 : J) : ThetaParameterSpace J →L[ℂ] ThetaParameterSpace J := LinearMap.toContinuousLinearMap
  { toFun := fun z => (0, Pi.single j0 z.1)
    map_add' := fun a b => by ext i <;> simp [Pi.single_add]
    map_smul' := fun c a => by ext i <;> simp [Pi.single_smul] }

def RayScalingMap (j0 : J) (r : ℝ) : ThetaParameterSpace J →L[ℂ] ThetaParameterSpace J := (r : ℂ) • UpdateZeroMap j0 + SingleFstMap j0

theorem Lr_apply (j0 : J) (r : ℝ) (z : ThetaParameterSpace J) :
    RayScalingMap j0 r z = (r • z.1, Function.update (r • z.2) j0 z.1) := by
  simp only [RayScalingMap, UpdateZeroMap, SingleFstMap, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  ext i
  · simp [Complex.coe_smul]
  · by_cases h : i = j0
    · subst h; simp
    · simp [Function.update_of_ne h, Complex.coe_smul, Pi.single_eq_of_ne h]

def ThetaOnParameters (α : Frac J) (z : ThetaParameterSpace J) : ℂ := theta α z.1 z.2

def Fr (j0 : J) (α : Frac J) (r : ℝ) (z : ThetaParameterSpace J) : ℂ := theta α (r • z.1) (Function.update (r • z.2) j0 z.1)

theorem Fr_eq (j0 : J) (α : Frac J) (r : ℝ) : Fr j0 α r = ThetaOnParameters α ∘ RayScalingMap j0 r := by
  funext z; simp [Fr, ThetaOnParameters, Lr_apply]

theorem ray_eq (j0 : J) (α : Frac J) (z : ThetaParameterSpace J) : ray j0 α z.1 z.2 = ∫ r in Ioi (0 : ℝ), Fr j0 α r z := rfl

def ThetaParameterDomain (J : Type) [Fintype J] : Set (ThetaParameterSpace J) := Dom J ×ˢ univ

theorem isOpen_thetaParameterDomain : IsOpen (ThetaParameterDomain J) := dom_open.prod isOpen_univ

theorem Lr_maps (j0 : J) {r : ℝ} (hr : 0 < r) {z : ThetaParameterSpace J} (hz : z ∈ ThetaParameterDomain J) : RayScalingMap j0 r z ∈ ThetaParameterDomain J := by
  rw [Lr_apply]; exact ⟨dom_smul hz.1 hr, mem_univ _⟩

theorem Fr_diff (h1a : T1a) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J) {r : ℝ} (hr : 0 < r)
    {z : ThetaParameterSpace J} (hz : z ∈ ThetaParameterDomain J) : DifferentiableAt ℂ (Fr j0 α r) z := by
  rw [Fr_eq]
  have hTh : DifferentiableOn ℂ (ThetaOnParameters α) (ThetaParameterDomain J) := (h1a J α hα).1
  exact (hTh.differentiableAt (isOpen_thetaParameterDomain.mem_nhds (Lr_maps j0 hr hz))).comp z (RayScalingMap j0 r).differentiableAt

theorem w_bound {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    K * (1 + (1 + r) * S) ^ n * (if r ≤ 1 then r ^ (n + 2) else (r ^ (n + 2))⁻¹) ≤
      K * (1 + 2 * S) ^ n * 2 * (1 + r ^ 2)⁻¹ := by
  have hq : 0 < 1 + r ^ 2 := by positivity
  split_ifs with h
  · have e1 : (1 + (1 + r) * S) ^ n ≤ (1 + 2 * S) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have e2 : r ^ (n + 2) ≤ 1 := pow_le_one₀ hr.le h
    have e3 : 1 ≤ 2 * (1 + r ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hq]; nlinarith
    calc K * (1 + (1 + r) * S) ^ n * r ^ (n + 2) ≤ K * (1 + 2 * S) ^ n * 1 := by gcongr
      _ ≤ K * (1 + 2 * S) ^ n * (2 * (1 + r ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  · push Not at h
    have e1 : 1 + (1 + r) * S ≤ r * (1 + 2 * S) := by nlinarith
    have e2 : (1 + (1 + r) * S) ^ n ≤ r ^ n * (1 + 2 * S) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 n
    have e4 : (r ^ 2)⁻¹ ≤ 2 * (1 + r ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
        div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      nlinarith
    have hrn : 0 < r ^ n := by positivity
    calc K * (1 + (1 + r) * S) ^ n * (r ^ (n + 2))⁻¹ ≤ K * (r ^ n * (1 + 2 * S) ^ n) * (r ^ (n + 2))⁻¹ := by
          gcongr
      _ = K * (1 + 2 * S) ^ n * (r ^ 2)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ K * (1 + 2 * S) ^ n * (2 * (1 + r ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

theorem Fr_bound {α : Frac J} {C : Set (J → J → ℂ)} {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ H ∈ C, ∀ Q : J → J → J → ℂ, ∀ r : ℝ, 0 < r → ‖theta α (r • H) Q‖ ≤
        K * (1 + ‖Q‖) ^ Fintype.card J * (if r ≤ 1 then r ^ (Fintype.card J + 2) else (r ^ (Fintype.card J + 2))⁻¹))
    (j0 : J) {S : ℝ} {r : ℝ} (hr : 0 < r) {y : ThetaParameterSpace J} (hy : y.1 ∈ C) (hyS : ‖y‖ ≤ S) :
    ‖Fr j0 α r y‖ ≤ K * (1 + 2 * S) ^ Fintype.card J * 2 * (1 + r ^ 2)⁻¹ := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hyS
  have hQ : ‖Function.update (r • y.2) j0 y.1‖ ≤ (1 + r) * S := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    by_cases h : i = j0
    · subst h; rw [Function.update_self]
      have := (norm_fst_le y).trans hyS
      nlinarith
    · rw [Function.update_of_ne h, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have := (norm_le_pi_norm y.2 i).trans ((norm_snd_le y).trans hyS)
      nlinarith
  refine (hKb _ hy _ r hr).trans ((le_trans ?_ (w_bound hK hS hr _)))
  have hw : 0 ≤ (if r ≤ 1 then r ^ (Fintype.card J + 2) else (r ^ (Fintype.card J + 2))⁻¹) := by
    split_ifs <;> positivity
  gcongr

theorem Lr_cont (j0 : J) (z : ThetaParameterSpace J) : Continuous (fun r : ℝ => RayScalingMap j0 r z) := by
  simp only [RayScalingMap, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  exact (continuous_ofReal.smul continuous_const).add continuous_const

theorem ray_fderiv (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J)
    {z0 : ThetaParameterSpace J} (hz0 : z0 ∈ ThetaParameterDomain J) :
    HasFDerivAt (fun z : ThetaParameterSpace J => ray j0 α z.1 z.2) (∫ r in Ioi (0 : ℝ), fderiv ℂ (Fr j0 α r) z0) z0 ∧
      Integrable (fun r => fderiv ℂ (Fr j0 α r) z0) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨ρ, hρ, hball⟩ := dom_ball hz0.1
  obtain ⟨K, hK, hKb⟩ := theta_bound h1a h1b hα hball (isCompact_closedBall _ _) (Fintype.card J + 2)
  set ε : ℝ := ρ / 2 with hεd
  have hε : 0 < ε := by positivity
  set S : ℝ := ‖z0‖ + ρ with hSd
  have hin : ∀ y ∈ Metric.ball z0 (2 * ε), y ∈ ThetaParameterDomain J ∧ y.1 ∈ Metric.closedBall z0.1 ρ ∧ ‖y‖ ≤ S := by
    intro y hy
    have h2 : 2 * ε = ρ := by rw [hεd]; ring
    rw [h2, Metric.mem_ball] at hy
    have h1 : y.1 ∈ Metric.closedBall z0.1 ρ := by
      rw [Metric.mem_closedBall]
      exact le_trans (by rw [Prod.dist_eq]; exact le_max_left _ _) hy.le
    refine ⟨⟨hball h1, mem_univ _⟩, h1, ?_⟩
    have : ‖y‖ ≤ ‖z0‖ + ‖y - z0‖ := by
      calc ‖y‖ = ‖z0 + (y - z0)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [← dist_eq_norm] at this
    rw [hSd]; linarith
  set bnd : ℝ → ℝ := fun r => K * (1 + 2 * S) ^ Fintype.card J * 2 * (1 + r ^ 2)⁻¹ with hbnd
  have hFb : ∀ r : ℝ, 0 < r → ∀ y ∈ Metric.ball z0 (2 * ε), ‖Fr j0 α r y‖ ≤ bnd r :=
    fun r hr y hy => Fr_bound hK hKb j0 hr (hin y hy).2.1 (hin y hy).2.2
  have hbi : Integrable bnd := integrable_inv_one_add_sq.const_mul _
  have hTh : DifferentiableOn ℂ (ThetaOnParameters α) (ThetaParameterDomain J) := (h1a J α hα).1
  have hcont : ∀ x ∈ ThetaParameterDomain J, ContinuousOn (fun r => Fr j0 α r x) (Ioi 0) := by
    intro x hx
    have : (fun r => Fr j0 α r x) = (ThetaOnParameters α) ∘ (fun r => RayScalingMap j0 r x) := by
      funext r; simp [Fr_eq]
    rw [this]
    exact hTh.continuousOn.comp (Lr_cont j0 x).continuousOn fun r hr => Lr_maps j0 hr hx
  have hz0b : z0 ∈ Metric.ball z0 (2 * ε) := Metric.mem_ball_self (by positivity)
  have hF'meas : AEStronglyMeasurable (fun r => fderiv ℂ (Fr j0 α r) z0) (volume.restrict (Ioi (0 : ℝ))) := by
    have hD : Measurable (fun r : ℝ => fderiv ℂ (ThetaOnParameters α) (RayScalingMap j0 r z0)) :=
      (measurable_fderiv ℂ (ThetaOnParameters α)).comp (Lr_cont j0 z0).measurable
    have hA : Measurable (fun r : ℝ => (fderiv ℂ (ThetaOnParameters α) (RayScalingMap j0 r z0)).comp (UpdateZeroMap j0)) :=
      (continuous_id.clm_comp continuous_const).measurable.comp hD
    have hB : Measurable (fun r : ℝ => (fderiv ℂ (ThetaOnParameters α) (RayScalingMap j0 r z0)).comp (SingleFstMap j0)) :=
      (continuous_id.clm_comp continuous_const).measurable.comp hD
    have hm : AEStronglyMeasurable (fun r : ℝ => (r : ℂ) • (fderiv ℂ (ThetaOnParameters α) (RayScalingMap j0 r z0)).comp (UpdateZeroMap j0) +
        (fderiv ℂ (ThetaOnParameters α) (RayScalingMap j0 r z0)).comp (SingleFstMap j0)) (volume.restrict (Ioi (0 : ℝ))) :=
      (continuous_ofReal.measurable.aestronglyMeasurable.smul hA.aestronglyMeasurable).add
        hB.aestronglyMeasurable
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hd := (hTh.differentiableAt (isOpen_thetaParameterDomain.mem_nhds (Lr_maps j0 hr hz0))).hasFDerivAt.comp z0
      (RayScalingMap j0 r).hasFDerivAt
    rw [← Fr_eq] at hd
    rw [hd.fderiv]
    simp [RayScalingMap, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, Complex.coe_smul]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [Complex.real_smul]
  have hbd : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball z0 ε,
      ‖fderiv ℂ (Fr j0 α r) x‖ ≤ bnd r / ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    exact cauchy_fderiv hε (fun y hy => (Fr_diff h1a hα j0 hr (hin y hy).1).differentiableWithinAt)
      (fun y hy => hFb r hr y hy) hx
  have hint : Integrable (fun r => fderiv ℂ (Fr j0 α r) z0) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.mono' (hbi.div_const ε).integrableOn hF'meas ?_
    filter_upwards [hbd] with r hr
    exact hr z0 (Metric.mem_ball_self hε)
  refine ⟨?_, hint⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z r => Fr j0 α r z)
    (F' := fun z r => fderiv ℂ (Fr j0 α r) z) (bound := fun r => bnd r / ε)
    (Metric.ball_mem_nhds z0 hε) ?_ ?_ hF'meas hbd (hbi.div_const ε).integrableOn ?_
  · filter_upwards [isOpen_thetaParameterDomain.mem_nhds hz0] with x hx
    exact (hcont x hx).aestronglyMeasurable measurableSet_Ioi
  · refine Integrable.mono' hbi.integrableOn ((hcont z0 hz0).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hFb r hr z0 hz0b
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    exact (Fr_diff h1a hα j0 hr (hin x (Metric.ball_subset_ball (by linarith) hx)).1).hasFDerivAt

end ArtinGaloisProofs.ThetaSmoothness
