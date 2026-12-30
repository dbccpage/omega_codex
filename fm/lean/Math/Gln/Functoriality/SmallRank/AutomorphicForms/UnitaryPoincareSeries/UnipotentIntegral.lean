import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.AdelicUnitaryBasic
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.IwasawaDecomposition
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {N : Subgroup (UnitaryWhittaker.UC S)} {M χ : UnitaryWhittaker.UC S → ℂ} {κ : ℝ}
def MM (ι : Type) [Fintype ι] : ℝ := 4 * (Fintype.card ι : ℝ) ^ 2 + 1
theorem MM_index_pos : 0 < MM ι := by unfold MM; positivity
structure UnipotentDecayData (N : Subgroup (UnitaryWhittaker.UC S)) (M χ : UnitaryWhittaker.UC S → ℂ) (κ : ℝ) : Prop where
  hS : IsHermitianInvolution S
  hN : IsClosed (N : Set (UnitaryWhittaker.UC S))
  ContinuousM : Continuous M
  bd : ∃ C, 0 ≤ C ∧ ∀ g, ‖M g‖ ≤ C * nrm g ^ (-κ)
  hκ : MM ι ≤ κ
  χc : Continuous χ
  χn : ∀ a, ‖χ a‖ = 1
  χm : ∀ a ∈ N, ∀ b ∈ N, χ (a * b) = χ a * χ b
def unipotentCharIntegral (ν : Measure N) (M χ : UnitaryWhittaker.UC S → ℂ) (g : UnitaryWhittaker.UC S) : ℂ := ∫ a, M (a.1 * g) * (χ a.1)⁻¹ ∂ν
theorem neg_le {x y c k : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hk : 0 ≤ k) (h : x ≤ y * c) :
    y ^ (-k) ≤ c ^ k * x ^ (-k) := by
  have := Real.rpow_le_rpow hx.le h hk
  rw [Real.mul_rpow hy.le hc.le] at this
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  exact this
theorem cS_pos : 0 < cS S := one_pos.trans_le one_le_cS
theorem nrm_le (hS : IsHermitianInvolution S) (a g : UnitaryWhittaker.UC S) {R : ℝ} (h : nrm g ≤ R) : nrm a ≤ nrm (a * g) * (cS S * R) := by
  have := nrm_mul (a * g) g⁻¹
  rw [mul_inv_cancel_right] at this
  exact this.trans (mul_le_mul_of_nonneg_left ((nrm_inv hS g).trans (mul_le_mul_of_nonneg_left h cS_pos.le))
    (nrm_pos _).le)
theorem shift (hS : IsHermitianInvolution S) (hk : 0 ≤ κ) (a g : UnitaryWhittaker.UC S) {R : ℝ} (h : nrm g ≤ R) :
    nrm (a * g) ^ (-κ) ≤ (cS S * R) ^ κ * nrm a ^ (-κ) :=
  neg_le (nrm_pos _) (nrm_pos _) (mul_pos cS_pos ((nrm_pos g).trans_le h)) hk (nrm_le hS a g h)
variable (ν : Measure N) [ν.IsHaarMeasure]
theorem intN (hS : IsHermitianInvolution S) (hN : IsClosed (N : Set (UnitaryWhittaker.UC S))) (h : MM ι ≤ κ) :
    Integrable (fun a : N => nrm a.1 ^ (-κ)) ν := (stVol ι S hS).2.2 N hN ν inferInstance κ h
theorem integrable_norm_rpow_neg_unipotent (hS : IsHermitianInvolution S) (hN : IsClosed (N : Set (UnitaryWhittaker.UC S))) (h : MM ι ≤ κ) (g) :
    Integrable (fun a : N => nrm (a.1 * g) ^ (-κ)) ν :=
  ((intN ν hS hN h).const_mul ((cS S * nrm g) ^ κ)).mono'
    ((nrm_cont.comp (continuous_subtype_val.mul continuous_const)).rpow_const
      fun _ => .inl (nrm_pos _).ne').aestronglyMeasurable (.of_forall fun a => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (nrm_pos _).le _)]
    exact shift hS (MM_index_pos.le.trans h) _ _ le_rfl)
theorem unif [ν.IsMulRightInvariant] (hS : IsHermitianInvolution S) (hN : IsClosed (N : Set (UnitaryWhittaker.UC S))) :
    ∃ C, ∀ g, ∫ a : N, nrm (a.1 * g) ^ (-(2 * MM ι)) ∂ν ≤ C := by
  refine ⟨(2 * cS S) ^ MM ι * ∫ a : N, nrm a.1 ^ (-MM ι) ∂ν, fun g => ?_⟩
  have bb : BddBelow (Set.range fun a : N => nrm (a.1 * g)) := ⟨1, by rintro _ ⟨a, rfl⟩; exact one_le_nrm _⟩
  have i1 : 1 ≤ ⨅ a : N, nrm (a.1 * g) := le_ciInf fun a => one_le_nrm _
  obtain ⟨a0, h0⟩ := exists_lt_of_ciInf_lt (f := fun a : N => nrm (a.1 * g)) (b := 2 * ⨅ a : N, nrm (a.1 * g))
    (by linarith)
  have M0 := MM_index_pos (ι := ι)
  rw [← integral_mul_right_eq_self _ a0, ← integral_const_mul]
  simp only [Subgroup.coe_mul, mul_assoc]
  refine integral_mono (integrable_norm_rpow_neg_unipotent ν hS hN (by linarith) _) ((intN ν hS hN le_rfl).const_mul _) fun a => ?_
  have h1 := ciInf_le bb (a * a0)
  simp only [Subgroup.coe_mul, mul_assoc] at h1
  have h2 := nrm_le hS a.1 (a0.1 * g) (R := 2 * nrm (a.1 * (a0.1 * g))) (by linarith)
  have p := nrm_pos (a.1 * (a0.1 * g))
  have := neg_le (nrm_pos a.1) (y := nrm (a.1 * (a0.1 * g)) ^ (2 : ℝ)) (by positivity) (c := 2 * cS S)
    (mul_pos two_pos cS_pos) M0.le (h2.trans_eq (by rw [Real.rpow_two]; ring))
  rwa [← Real.rpow_mul p.le, mul_neg] at this
variable {ν} (h : UnipotentDecayData N M χ κ)
include h
theorem UnipotentDecayData.k0 : 0 ≤ κ := MM_index_pos.le.trans h.hκ
theorem UnipotentDecayData.ne (a) : χ a ≠ 0 := fun e => by simpa [e] using h.χn a
theorem UnipotentDecayData.nrm_eq (a g) : ‖M g * (χ a)⁻¹‖ = ‖M g‖ := by rw [norm_mul, norm_inv, h.χn, inv_one, mul_one]
theorem UnipotentDecayData.continuous_mul_char_inv : Continuous fun p : N × UnitaryWhittaker.UC S => M (p.1.1 * p.2) * (χ p.1.1)⁻¹ :=
  (h.ContinuousM.comp (by fun_prop)).mul ((h.χc.comp (by fun_prop)).inv₀ fun _ => h.ne _)
theorem UnipotentDecayData.dom : ∃ C, 0 ≤ C ∧ ∀ R a b g, nrm g ≤ R → ‖M (a * g) * (χ b)⁻¹‖ ≤ C * (cS S * R) ^ κ * nrm a ^ (-κ) :=
  let ⟨C, C0, hC⟩ := h.bd
  ⟨C, C0, fun R a b g hg => by
    rw [h.nrm_eq, mul_assoc]
    exact (hC _).trans (mul_le_mul_of_nonneg_left (shift h.hS h.k0 a g hg) C0)⟩
theorem UnipotentDecayData.int (g) : Integrable (fun a : N => M (a.1 * g) * (χ a.1)⁻¹) ν :=
  let ⟨_, _, hC⟩ := h.dom
  ((intN ν h.hS h.hN h.hκ).const_mul _).mono' (h.continuous_mul_char_inv.comp (Continuous.prodMk_left g)).aestronglyMeasurable
    (.of_forall fun a => hC _ a.1 a.1 g le_rfl)
theorem UnipotentDecayData.cont : Continuous (unipotentCharIntegral ν M χ) := by
  obtain ⟨C, -, hC⟩ := h.dom
  have := locallyCompactSpace_closed_subgroup h.hN
  refine continuous_iff_continuousAt.2 fun g0 => continuousAt_of_dominated
    (bound := fun a => C * (cS S * (nrm g0 + 1)) ^ κ * nrm a.1 ^ (-κ)) (.of_forall fun g => (h.int g).1) ?_
    ((intN ν h.hS h.hN h.hκ).const_mul _) (.of_forall fun a => (h.continuous_mul_char_inv.comp (Continuous.prodMk_right a)).continuousAt)
  filter_upwards [nrm_cont.continuousAt.eventually (eventually_le_nhds (lt_add_one (nrm g0)))] with g hg
  exact .of_forall fun a => hC _ _ _ _ hg
theorem UnipotentDecayData.eqv [ν.IsMulRightInvariant] {b} (hb : b ∈ N) (g) : unipotentCharIntegral ν M χ (b * g) = χ b * unipotentCharIntegral ν M χ g := by
  rw [unipotentCharIntegral, unipotentCharIntegral, ← integral_mul_right_eq_self (fun a : N => M (a.1 * g) * (χ a.1)⁻¹) ⟨b, hb⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have := h.ne b
  simp only [Subgroup.coe_mul, mul_assoc, h.χm _ a.2 _ hb]
  field_simp
theorem UnipotentDecayData.bound [ν.IsMulRightInvariant] {k : ℝ} (k0 : 0 ≤ k) (hk : k + 2 * MM ι ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ g L, 0 < L →
    (∀ a ∈ N, L ≤ nrm (a * g)) → ‖unipotentCharIntegral ν M χ g‖ ≤ C * L ^ (-k) := by
  obtain ⟨C, C0, hC⟩ := h.bd
  obtain ⟨B, hB⟩ := unif ν h.hS h.hN
  have M0 := MM_index_pos (ι := ι)
  have B0 : 0 ≤ B := (integral_nonneg fun a => Real.rpow_nonneg (nrm_pos _).le _).trans (hB 1)
  refine ⟨C * B, by positivity, fun g L L0 hL => ?_⟩
  refine (norm_integral_le_of_norm_le ((integrable_norm_rpow_neg_unipotent ν h.hS h.hN (κ := 2 * MM ι) (by linarith) g).const_mul
    (C * L ^ (-k))) (.of_forall fun a => ?_)).trans ?_
  · rw [h.nrm_eq, mul_assoc]
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ C0)
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_nrm _) (y := -κ) (z := -k + -(2 * MM ι)) (by linarith)).trans ?_
    rw [Real.rpow_add (nrm_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos L0 (hL _ a.2) (by linarith))
      (Real.rpow_nonneg (nrm_pos _).le _)
  · rw [integral_const_mul, mul_right_comm C B]
    exact mul_le_mul_of_nonneg_left (hB g) (by positivity)
theorem UnipotentDecayData.fix (μ : Measure (UnitaryWhittaker.UC S)) [μ.IsHaarMeasure] {α : UnitaryWhittaker.UC S → ℂ} (αc : Continuous α)
    (αs : HasCompactSupport α) (hα : ∀ g, ∫ y, α y * M (g * y) ∂μ = M g) (g) :
    ∫ y, α y * unipotentCharIntegral ν M χ (g * y) ∂μ = unipotentCharIntegral ν M χ g := by
  obtain ⟨C, C0, hC⟩ := h.dom
  have := locallyCompactSpace_closed_subgroup h.hN
  obtain ⟨R, hR⟩ := αs.isCompact.bddAbove_image (nrm_cont.comp (continuous_const_mul g)).continuousOn
  simp only [unipotentCharIntegral, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [← mul_assoc]
    rw [integral_mul_const, hα]
  · refine ((αc.integrable_of_hasCompactSupport αs).norm.mul_prod
      ((intN ν h.hS h.hN h.hκ).const_mul (C * (cS S * R) ^ κ))).mono'
      ((αc.comp continuous_fst).mul (h.continuous_mul_char_inv.comp (continuous_snd.prodMk
        (continuous_const.mul continuous_fst)))).aestronglyMeasurable (.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]
    by_cases e : α p.1 = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (hC _ _ _ _ (hR ⟨_, subset_tsupport _ e, rfl⟩)) (norm_nonneg _)
theorem UnipotentDecayData.integrable_haar_of_decay (μ : Measure (UnitaryWhittaker.UC S)) [μ.IsHaarMeasure] : Integrable M μ :=
  let ⟨C, _, hC⟩ := h.bd
  ((integrable_nrm_rpow_neg h.hS μ h.hκ).const_mul C).mono' h.ContinuousM.aestronglyMeasurable (.of_forall hC)
end UnitaryConverseTheorem.UnipotentIntegralDecay
end
end
section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker
section abs
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [LocallyCompactSpace R]
  [T2Space R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
theorem transp (e : A ≃ₜ* R) (ν : Measure A) [ν.IsHaarMeasure] (μ : Measure R) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ (∀ f : R → ℂ, ∫ y, f y ∂μ = c * ∫ a, f (e a) ∂ν) ∧
      (∀ f : R → ℂ, Integrable (fun a => f (e a)) ν → Integrable f μ) ∧
      (ν.IsMulRightInvariant → μ.IsMulRightInvariant) := by
  obtain ⟨c, c0, rfl⟩ := haar_eq_smul μ (ν.map e)
  let e' := e.toHomeomorph.toMeasurableEquiv
  have hm : Measurable e := e.continuous.measurable
  refine ⟨c, NNReal.coe_pos.2 (pos_iff_ne_zero.2 c0), fun f => ?_, fun f hf => ?_, fun _ => ⟨fun g => ?_⟩⟩
  · rw [integral_smul_nnreal_measure, show ∫ y, f y ∂ν.map e = ∫ a, f (e a) ∂ν from integral_map_equiv e' f]
    simp [NNReal.smul_def]
  · exact ((integrable_map_equiv e' f).2 hf).smul_measure_nnreal
  · obtain ⟨g, rfl⟩ := e.surjective g
    rw [Measure.map_smul _ (measurable_mul_const _).aemeasurable, Measure.map_map (measurable_mul_const _) hm,
      show (fun x => x * e g) ∘ e = e ∘ fun x => x * g from funext fun x => by simp,
      ← Measure.map_map hm (measurable_mul_const _), map_mul_right_eq_self]
variable (μ : Measure R) [μ.IsHaarMeasure] (ν : Measure A) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {j : A →* R} (jc : Continuous j) {β : R → ℝ≥0} (βc : Continuous β) (hβ : ∀ x, ∫⁻ a, β (j a * x) ∂ν = 1)
include jc βc hβ
theorem lintegral_weight_unfold {f : R → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, β y * ∫⁻ a, f (j a * y) ∂ν ∂μ = ∫⁻ y, f y ∂μ := by
  have := haar_inv_of_right ν
  have bm : Measurable fun y => (β y : ℝ≥0∞) := βc.measurable.coe_nnreal_ennreal
  have jm := jc.measurable
  simp only [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have e : ∀ a, ∫⁻ y, β y * f (j a * y) ∂μ = ∫⁻ y, β (j a⁻¹ * y) * f y ∂μ := fun a => by
    rw [← lintegral_mul_left_eq_self (fun y => β (j a⁻¹ * y) * f y) (j a)]; simp
  simp only [e]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_inv_eq_self (fun a => (β (j a * y) : ℝ≥0∞)), hβ, one_mul]
theorem integral_unfolding_cutoff {F : R → ℂ} (Fc : Continuous F) (hF : Integrable F μ) :
    ∫ y, (β y : ℝ) * ∫ a, F (j a * y) ∂ν ∂μ = ∫ y, F y ∂μ := by
  have jm := jc.measurable
  have pm : Measurable fun p : R × A => j p.2 * p.1 := by fun_prop
  have e : ((μ.withDensity fun y => β y).prod ν).map (fun p => j p.2 * p.1) = μ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf pm, lintegral_prod (fun p : R × A => f (j p.2 * p.1)) (hf.comp pm).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ βc.measurable.coe_nnreal_ennreal 
        (Measurable.lintegral_prod_right' (f := fun p : R × A => f (j p.2 * p.1)) (hf.comp pm)),
      ← lintegral_weight_unfold μ ν jc βc hβ hf]
    rfl
  rw [← e] at hF
  conv_rhs => rw [← e, integral_map pm.aemeasurable Fc.aestronglyMeasurable,
    integral_prod (fun p : R × A => F (j p.2 * p.1)) ((integrable_map_measure Fc.aestronglyMeasurable pm.aemeasurable).1 hF),
    integral_withDensity_eq_integral_smul βc.measurable]
  simp [NNReal.smul_def]
end abs
section con
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem unimod_rad (hS : IsHermitianInvolution S) {τ : ι → ι} {wt : ι → ℤ} (h1 : ∀ i j, S i j = if j = τ i then 1 else 0)
    (h2 : ∀ i, wt (τ i) = -wt i) {N : Subgroup (UnitaryWhittaker.UC S)} (hN : ∀ g, g ∈ N ↔ Rad wt (mat g))
    (hc : IsClosed (N : Set (UnitaryWhittaker.UC S))) (ν : Measure N) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  refine WhittakerFunctionals.right_of_contract hc (fun n hn V hV => ?_) ν
  let d : ℝ → ι → ℂ := fun s i => (Real.exp (-(s * wt i)) : ℝ)
  have hd : ∀ s, diagonal (d s) * S * (diagonal (d s))ᴴ = S := fun s => Matrix.ext fun i j => by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, h1]
    split_ifs with h
    · simp only [h, d, Pi.star_apply, h2, RCLike.star_def, Complex.conj_ofReal, mul_one]
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    · simp
  let t := fun s => mkU hS _ (hd s)
  have e : ∀ s x i j, mat (t s * x * (t s)⁻¹) i j = (Real.exp (-(s * ((wt i : ℝ) - wt j))) : ℝ) * mat x i j :=
    fun s x i j => by
      have : (t s)⁻¹ = t (-s) := inv_eq_of_mul_eq_one_right (mat_inj (by
        rw [mat_mul, mat_mkU, mat_mkU, diagonal_mul_diagonal, mat_one, ← diagonal_one]
        congr 1; funext i; simp only [d]; rw [← Complex.ofReal_mul, ← Real.exp_add]; simp))
      rw [mat_mul, mat_mul, this, mat_mkU, mat_mkU, mul_diagonal, diagonal_mul, mul_right_comm]
      simp only [d]
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have : Tendsto (fun s => t s * n * (t s)⁻¹) atTop (𝓝 1) := by
    rw [(mat_emb hS).isInducing.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Function.comp, e, mat_one]
    rcases lt_trichotomy (wt j) (wt i) with h | h | h
    · rw [one_apply_ne (fun q => by simp [q] at h), ← zero_mul (mat n i j), ← Complex.ofReal_zero]
      have : (0 : ℝ) < (wt i : ℝ) - wt j := by
        have : (wt j : ℝ) < wt i := by exact_mod_cast h
        linarith
      exact ((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const this))).mul_const _
    · simp [h, (hN _).1 hn i j h.ge]
    · simp [(hN _).1 hn i j h.le, one_apply_ne (show i ≠ j from fun q => by simp [q] at h)]
  obtain ⟨s, hs⟩ := (this.eventually hV).exists
  refine ⟨t s, fun x => ?_, hs⟩
  rw [hN, hN]
  refine forall₃_congr fun i j _ => ?_
  rw [e]
  by_cases h : i = j
  · simp [h]
  · simp [one_apply_ne h]
theorem diag_le (hS : IsHermitianInvolution S) : ∃ C, 1 ≤ C ∧ ∀ (a b k : UnitaryWhittaker.UC S) (d : ι → ℂ) (i), mat a i i = 1 → mat b = diagonal d →
    k ∈ RealUnitaryMaximalCompact S → ‖d i‖ ≤ C * nrm (a * b * k) := by
  obtain ⟨R, hR⟩ := (isCompact_realUnitaryMaximalCompact hS).bddAbove_image nrm_cont.continuousOn
  have R1 : 1 ≤ R := (one_le_nrm 1).trans (hR ⟨1, one_mem _, rfl⟩)
  refine ⟨cS S * R, one_le_mul_of_one_le_of_one_le one_le_cS R1, fun a b k d i ha hb hk => ?_⟩
  have h1 := nrm_le hS (a * b) k (hR ⟨k, hk, rfl⟩)
  have h2 := le_n1 (mat (a * b)) i i
  rw [mat_mul, hb, mul_diagonal, ha, one_mul, ← hb, ← mat_mul] at h2
  rw [nrm_eq (a * b)] at h1
  linarith
end con
end UnitaryConverseTheorem.UnipotentIntegralDecay
end
end
section
open NumberField MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker AdelicUnitaryBasics
open UnitaryLift (GG OddUnitaryBorelRadical OddFormMatrix EvenFormMatrix UnramifiedTraceCharacter archimedeanProjection pV archimedeanInclusion₂ ArchimedeanUnitarySubgroup FiniteAdelicSubgroup mG anisotropicDiagonalElement wG V)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem hSG : IsHermitianInvolution (OddFormMatrix n ℂ) := ⟨UnitaryLift.oddFormMatrix_conjTranspose, UnitaryLift.oddFormMatrix_mul_self⟩
theorem mem_semilocalNorm_iff_rad {g : UnitaryLift.RealOddUnitary n} : g ∈ RealUnipotentSubgroup n ↔ Rad (wG (wtB n)) (UnitaryWhittaker.mat g) := AdelicUnitaryBasics.mem_NG_iff_rad (A := ℂ)
theorem isClosed_semilocalNorm : IsClosed (RealUnipotentSubgroup n : Set (UnitaryLift.RealOddUnitary n)) := (isClosed_unipotentRadicalGL (wG (wtB n))).preimage continuous_subtype_val
instance : LocallyCompactSpace (RealUnipotentSubgroup n) := locallyCompactSpace_closed_subgroup isClosed_semilocalNorm
instance : (haarAny (RealUnipotentSubgroup n)).IsMulRightInvariant :=
  unimod_rad hSG (τ := Sum.map Sum.swap id) (wt := wG (wtB n))
    (by rintro ((i | i) | i) ((j | j) | j) <;> simp [OddFormMatrix, EvenFormMatrix, one_apply, eq_comm])
    (by rintro ((i | i) | i) <;> simp [wG, wtB]) (fun _ => mem_semilocalNorm_iff_rad) isClosed_semilocalNorm _
theorem MM_IG_eq : MM (UnitaryLift.OddUnitaryIndex n) = 4 * (2 * n + 1) ^ 2 + 1 := by simp [MM]; ring
def Mw (t : ArchimedeanTestVectors σ0) (x : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.RealOddUnitary n) : ℂ := starRingEnd ℂ ((σ0.re x).co (t.u x) (t.u' x) g)
def ww (t : ArchimedeanTestVectors σ0) (x : AutomorphicRepresentationsGL.CP E) : UnitaryLift.RealOddUnitary n → ℂ := unipotentCharIntegral (haarAny (RealUnipotentSubgroup n)) (Mw t x) (ψ.re x)
theorem w_eq (t : ArchimedeanTestVectors σ0) (g) : t.w g = ∏ x, ww t x (archimedeanProjection x g) := rfl
theorem continuous_semilocal_superdiagSum : Continuous fun g : UnitaryLift.RealOddUnitary n => UnitaryLift.whittakerArgument (A := ℂ) g := by
  show Continuous fun g : GG n ℂ => UnitaryLift.whittakerArgument g
  simp_rw [AdelicUnitaryBasics.superdiagSum_eq_sum_reindexGL, AdelicUnitaryBasics.reindexGL_apply₂]
  exact continuous_finsetSum _ fun i _ => (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
theorem ld (hκ : MM (UnitaryLift.OddUnitaryIndex n) ≤ κ) (t : ArchimedeanTestVectors σ0) (x) : UnipotentDecayData (RealUnipotentSubgroup n) (Mw t x) (ψ.re x) κ where
  hS := hSG
  hN := isClosed_semilocalNorm
  ContinuousM := Complex.continuous_conj.comp (WhittakerL2Bounds.co_cont _ _ _)
  bd := by
    obtain ⟨C, hC⟩ := σ0.decay x _ _ (t.kf x).1 (t.kf x).2
    refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
    rw [Mw, Complex.norm_conj]
    exact (hC g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (nrm_pos _).le _))
  hκ := hκ
  χc := by
    classical
    exact ψ.ps.cont.comp ((continuous_const.prodMk ((continuous_single (A := fun _ => ℂ) x).comp continuous_semilocal_superdiagSum)).prodMk
      continuous_const)
  χn a := ψ.ps.nrm _
  χm a ha b hb := by
    have : UnitaryLift.whittakerArgument (A := ℂ) (a * b : UnitaryLift.RealOddUnitary n) = UnitaryLift.whittakerArgument (A := ℂ) a + UnitaryLift.whittakerArgument (A := ℂ) b := AdelicUnitaryBasics.superdiagSum_mul₂ ha hb
    simp only [UnramifiedTraceCharacter.re, this, ← AddChar.map_add_eq_mul, Prod.mk_add_mk, Pi.single_add, add_zero]
theorem pC_mem_NR_of_mem_NG {ν : UnitaryLift.AdelicOddUnitary E n} (h : ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (x) : archimedeanProjection x ν ∈ RealUnipotentSubgroup n := mem_semilocalNorm_iff_rad.2 fun a b hab => by
  have := AdelicUnitaryBasics.mem_NG_iff_rad.1 h a b hab
  show eC x (UnitaryLift.mat ν a b) = _
  rw [this, AdelicUnitaryBasics.one_ap]
theorem jI_mem_NG {y : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n} (h : ∀ x, y x ∈ RealUnipotentSubgroup n) : archimedeanComponentsHom y ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := AdelicUnitaryBasics.mem_NG_iff_rad.2 fun a b hab =>
  adele_ext_components (fun x => by
    have := mem_semilocalNorm_iff_rad.1 (h x) a b hab
    rw [← complexComponent_archimedeanEmbedding y x] at this
    exact this.trans (AdelicUnitaryBasics.one_ap _ a b).symm) fun v => by
    have := congrArg (fun g => UnitaryLift.mat g a b) (finiteComponent_archimedeanEmbedding y v)
    exact this.trans (AdelicUnitaryBasics.one_ap _ a b).symm
theorem chi_inf (hP : PlaceDecomposition ψ n) {ν : UnitaryLift.AdelicOddUnitary E n} (h : ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (h' : ν ∈ ArchimedeanUnitarySubgroup E n) :
    ψ.χ (UnitaryLift.whittakerArgument ν) = ∏ x, ψ.re x (archimedeanProjection x ν) := by
  rw [hP.2.2.2.2.2.2.2.2.1 ν h]
  simp only [mem_Ginf_iff_finiteComponent_eq_one.1 h', AdelicUnitaryBasics.superdiagSum_one₃, AdelicUnitaryBasics.localAddChar_zero, finprod_one, mul_one]
variable (hκ : MM (UnitaryLift.OddUnitaryIndex n) ≤ κ) (t : ArchimedeanTestVectors σ0)
include hκ
theorem w_cont : Continuous t.w := continuous_finsetProd _ fun x _ => (ld hκ t x).cont.comp (continuous_complexComponent₂ x)
theorem w_eqv (hP : PlaceDecomposition ψ n) {ν : UnitaryLift.AdelicOddUnitary E n} (h : ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (h' : ν ∈ ArchimedeanUnitarySubgroup E n) (g) :
    t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g := by
  rw [chi_inf hP h h', w_eq, w_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => by rw [map_mul]; exact (ld hκ t x).eqv (pC_mem_NR_of_mem_NG h x) _
omit hκ t in
theorem ex_w : ∃ t : ArchimedeanTestVectors σ0, t.w ≠ 0 := by
  choose u u' a b g hg using σ0.gen
  refine ⟨⟨u, u', fun w => ⟨a w, b w⟩⟩, fun e => ?_⟩
  have := congrFun e (archimedeanComponentsHom g)
  rw [w_eq, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
  obtain ⟨x, -, hx⟩ := this
  rw [complexComponent_archimedeanEmbedding] at hx
  have i : (haarAny (RealUnipotentSubgroup n)).IsHaarMeasure := inferInstance
  exact hg x (haarAny (RealUnipotentSubgroup n)) i hx
omit hκ t in
theorem low : ∃ C, 1 ≤ C ∧ ∀ (s : Fin n → ℂˣ) (g : UnitaryLift.RealOddUnitary n), (∃ ν ∈ OddUnitaryBorelRadical n ℂ, ∃ ε, ∃ k : GG n ℂ, UnitaryLift.mat k * (UnitaryLift.mat k)ᴴ = 1 ∧
      (g : GG n ℂ) = ν * mG (SymplecticTransfer.dg s) * anisotropicDiagonalElement ε * k) → ∀ i, ∀ a ∈ RealUnipotentSubgroup n, max ‖(s i : ℂ)‖ ‖(s i : ℂ)‖⁻¹ ≤ C * nrm (a * g) := by
  obtain ⟨C, C1, hC⟩ := diag_le (hSG (n := n))
  refine ⟨C, C1, ?_⟩
  rintro s _ ⟨ν, hν, ε, k, hk, rfl⟩ i a ha
  have d : UnitaryLift.mat (mG (SymplecticTransfer.dg s) * anisotropicDiagonalElement ε : GG n ℂ) =
      diagonal (Sum.elim (Sum.elim (fun i => (s i).val) fun i => star ((s i)⁻¹).val) fun _ => ε.1) := by
    show fromBlocks (fromBlocks (SymplecticTransfer.dg s).val 0 0 ((SymplecticTransfer.dg s)⁻¹).valᴴ) 0 0 1 * fromBlocks 1 0 0 (diagonal fun _ => ε.1) = _
    rw [← fromBlocks_diagonal, ← fromBlocks_diagonal, fromBlocks_multiply]
    simp [SymplecticTransfer.dg, diagonal_conjTranspose, Pi.star_def]
  have k0 : ∀ ν b c k : UnitaryLift.RealOddUnitary n, ν ∈ RealUnipotentSubgroup n → k ∈ RealUnitaryMaximalCompact _ → ∀ d, UnitaryWhittaker.mat (b * c) = diagonal d → ∀ i,
      ‖d i‖ ≤ C * nrm (a * (ν * b * c * k)) := fun ν b c k hν hk d hd i => by
    simpa only [mul_assoc] using hC (a * ν) (b * c) k d i
      ((mem_semilocalNorm_iff_rad.1 (mul_mem ha hν) i i le_rfl).trans (one_apply_eq i)) hd hk
  have k1 := k0 ν (mG (SymplecticTransfer.dg s) : GG n ℂ) (anisotropicDiagonalElement ε : GG n ℂ) k hν (mem_realUnitaryMaximalCompact.2 hk) _ d
  exact max_le (k1 (.inl (.inl i))) (le_of_eq_of_le (by simp) (k1 (.inl (.inr i))))
omit hκ in
theorem w_inf {κ' : ℝ} (h : n * |κ'| + 3 * MM (UnitaryLift.OddUnitaryIndex n) ≤ κ) : ∃ C, ∀ g (s : AutomorphicRepresentationsGL.CP E → Fin n → ℂˣ),
    (∀ x, ∃ ν ∈ OddUnitaryBorelRadical n ℂ, ∃ ε, ∃ k : GG n ℂ, UnitaryLift.mat k * (UnitaryLift.mat k)ᴴ = 1 ∧
      (archimedeanProjection x g : GG n ℂ) = ν * mG (SymplecticTransfer.dg (s x)) * anisotropicDiagonalElement ε * k) →
    ‖t.w g‖ ≤ C * (∏ x, ∏ i, max ‖(s x i : ℂ)‖ ‖(s x i : ℂ)‖⁻¹) ^ (-κ') := by
  have M0 := MM_index_pos (ι := UnitaryLift.OddUnitaryIndex n)
  have k0 : 0 ≤ n * |κ'| := by positivity
  choose B B0 hB using fun x => (ld (by linarith) t x).bound (ν := haarAny _) k0 (by linarith)
  obtain ⟨C, C1, hC⟩ := low (n := n)
  refine ⟨∏ x, B x * C ^ (n * |κ'|), fun g s hs => ?_⟩
  have m1 : ∀ z : ℂˣ, 1 ≤ max ‖(z : ℂ)‖ ‖(z : ℂ)‖⁻¹ := fun z => by
    rcases le_total 1 ‖(z : ℂ)‖ with h | h
    exacts [le_max_of_le_left h, le_max_of_le_right ((one_le_inv₀ (norm_pos_iff.2 z.ne_zero)).2 h)]
  have p1 : ∀ x, 1 ≤ ∏ i, max ‖(s x i : ℂ)‖ ‖(s x i : ℂ)‖⁻¹ := fun x => 
    (Finset.prod_const_one (s := Finset.univ)).ge.trans (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => m1 _)
  rw [w_eq, norm_prod, ← Real.finsetProd_rpow _ _ (fun x _ => zero_le_one.trans (p1 x)), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => ?_
  set P := ∏ i, max ‖(s x i : ℂ)‖ ‖(s x i : ℂ)‖⁻¹
  have P0 : 0 < P := one_pos.trans_le (p1 x)
  have C0 : 0 < C := one_pos.trans_le C1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · refine (hB x _ 1 one_pos fun _ _ => one_le_nrm _).trans_eq ?_
    subst h0; simp [P]
  have n0 : (n : ℝ) ≠ 0 := by positivity
  refine (hB x _ (P ^ (n : ℝ)⁻¹ / C) (by positivity) fun a ha => ?_).trans ?_
  · rw [div_le_iff₀' C0, Real.rpow_inv_le_iff_of_pos P0.le (mul_pos C0 (nrm_pos _)).le (by positivity), Real.rpow_natCast]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => zero_le_one.trans (m1 _)) fun i _ => hC _ _ (hs x) i a ha
  · rw [mul_assoc (B x)]
    refine mul_le_mul_of_nonneg_left ?_ (B0 x)
    rw [Real.div_rpow (by positivity) C0.le, ← Real.rpow_mul P0.le, Real.rpow_neg C0.le, div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (p1 x) ?_) (by positivity)
    rw [mul_neg, inv_mul_cancel_left₀ n0]
    exact neg_le_neg (le_abs_self _)
end UnitaryConverseTheorem.UnipotentIntegralDecay
end
end
section
open NumberField MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker AdelicUnitaryBasics
open UnitaryLift (GG OddUnitaryBorelRadical OddFormMatrix EvenFormMatrix UnramifiedTraceCharacter Sigma0 archimedeanProjection pV archimedeanInclusion₂ ArchimedeanUnitarySubgroup FiniteAdelicSubgroup mG anisotropicDiagonalElement wG V)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem isClosed_Ginf : IsClosed (ArchimedeanUnitarySubgroup E n : Set (UnitaryLift.AdelicOddUnitary E n)) := by
  have : (ArchimedeanUnitarySubgroup E n : Set (UnitaryLift.AdelicOddUnitary E n)) = {g | iP g = g} :=
    Set.ext fun g => ⟨fun h => archimedeanEmbedding_complexComponent h, fun (h : iP g = g) => h ▸ archimedeanComponentsHom_mem _⟩
  rw [this]; exact isClosed_eq continuous_archimedeanPart continuous_id
instance : LocallyCompactSpace (ArchimedeanUnitarySubgroup E n) := locallyCompactSpace_closed_subgroup isClosed_Ginf
instance : IsTopologicalGroup (ArchimedeanUnitarySubgroup E n) := inferInstance
instance : SecondCountableTopology (ArchimedeanUnitarySubgroup E n) := inferInstance
instance : T2Space (ArchimedeanUnitarySubgroup E n) := inferInstance
instance : BorelSpace (ArchimedeanUnitarySubgroup E n) := inferInstance
instance : SFinite (haarAny (ArchimedeanUnitarySubgroup E n)) := WhittakerL2Bounds.sFinite_haarAny
theorem sFinite_of_isFiniteMeasure {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] : SFinite μ := inferInstance
abbrev ArchimedeanUnipotentSubgroup (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n)
instance : LocallyCompactSpace (ArchimedeanUnipotentSubgroup E n) := locallyCompactSpace_closed_subgroup ((isClosed_radU _).preimage continuous_subtype_val)
instance : IsTopologicalGroup (ArchimedeanUnipotentSubgroup E n) := inferInstance
instance : SecondCountableTopology (ArchimedeanUnipotentSubgroup E n) := inferInstance
instance : T2Space (ArchimedeanUnipotentSubgroup E n) := inferInstance
instance : BorelSpace (ArchimedeanUnipotentSubgroup E n) := inferInstance
theorem piH (ι A : Type) [Fintype ι] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] :
  (Measure.pi fun _ : ι => haarAny A).IsHaarMeasure := inferInstance
theorem piR (ι A : Type) [Fintype ι] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] [(haarAny A).IsMulRightInvariant] :
  (Measure.pi fun _ : ι => haarAny A).IsMulRightInvariant := inferInstance
instance : (Measure.pi fun _ : AutomorphicRepresentationsGL.CP E => haarAny (RealUnipotentSubgroup n)).IsHaarMeasure := piH _ _
instance : (Measure.pi fun _ : AutomorphicRepresentationsGL.CP E => haarAny (UnitaryLift.RealOddUnitary n)).IsHaarMeasure := piH _ _
def eN : (AutomorphicRepresentationsGL.CP E → RealUnipotentSubgroup n) ≃ₜ* ArchimedeanUnipotentSubgroup E n where
  toFun x := ⟨eInf fun w => (x w).1, jI_mem_NG fun w => (x w).2⟩
  invFun g w := ⟨archimedeanProjection w g.1.1, pC_mem_NR_of_mem_NG g.2 w⟩
  left_inv x := funext fun w => Subtype.ext (complexComponent_archimedeanEmbedding _ w)
  right_inv g := Subtype.ext (eInf.right_inv g.1)
  map_mul' x y := Subtype.ext (map_mul eInf (fun w => (x w).1) fun w => (y w).1)
  continuous_toFun := (eInf.continuous.comp (continuous_pi fun w =>
    continuous_subtype_val.comp (continuous_apply w))).subtype_mk _
  continuous_invFun := continuous_pi fun w =>
    ((continuous_complexComponent₂ w).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
theorem pC_eN_apply (x : AutomorphicRepresentationsGL.CP E → RealUnipotentSubgroup n) (w) : archimedeanProjection w (eN x).1.1 = (x w).1 := complexComponent_archimedeanEmbedding _ w
instance : (haarAny (ArchimedeanUnipotentSubgroup E n)).IsMulRightInvariant := by
  obtain ⟨_, _, _, _, h⟩ := transp (eN (E := E) (n := n)) (Measure.pi fun _ => haarAny _) (haarAny _)
  exact h (piR _ _)
def ArchimedeanCoefficientProduct (t : ArchimedeanTestVectors σ0) (y : ArchimedeanUnitarySubgroup E n) : ℂ := ∏ x, Mw t x (archimedeanProjection x y.1)
theorem w_I (hP : PlaceDecomposition ψ n) : ∃ c : ℝ, 0 < c ∧ ∀ (t : ArchimedeanTestVectors σ0) (y : ArchimedeanUnitarySubgroup E n),
    ∫ a : ArchimedeanUnipotentSubgroup E n, ArchimedeanCoefficientProduct t (a.1 * y) * (ψ.χ (UnitaryLift.whittakerArgument a.1.1))⁻¹ ∂haarAny _ = c * t.w y.1 := by
  obtain ⟨c, c0, h, -⟩ := transp (eN (E := E) (n := n)) (Measure.pi fun _ => haarAny _) (haarAny _)
  refine ⟨c, c0, fun t y => ?_⟩
  rw [h, w_eq]
  simp only [ww, unipotentCharIntegral]
  rw [← integral_fintype_prod_eq_prod]
  congr 2; funext a
  rw [chi_inf hP (ν := (eN a).1.1) (eN a).2 (eN a).1.2, ArchimedeanCoefficientProduct, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp only [Subgroup.coe_mul, map_mul, pC_eN_apply]
variable (hκ : MM (UnitaryLift.OddUnitaryIndex n) ≤ κ) (t : ArchimedeanTestVectors σ0)
include hκ
theorem continuous_MI : Continuous (ArchimedeanCoefficientProduct t) :=
  continuous_finsetProd _ fun x _ => (ld hκ t x).ContinuousM.comp ((continuous_complexComponent₂ x).comp continuous_subtype_val)
theorem integrable_MI : Integrable (ArchimedeanCoefficientProduct t) (haarAny _) := by
  obtain ⟨c, c0, -, h, -⟩ := transp (eInf (E := E) (n := n)) (Measure.pi fun _ => haarAny _) (haarAny _)
  refine h _ ?_
  simp only [ArchimedeanCoefficientProduct, complexComponent_eInf]
  exact Integrable.fintype_prod fun x => (ld hκ t x).integrable_haar_of_decay _
theorem w_L1 (hP : PlaceDecomposition ψ n) (β) (hβ : IsArchimedeanBruhatFunction β) : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤ := by
  obtain ⟨c, c0, h⟩ := w_I (σ0 := σ0) hP
  have u := lintegral_weight_unfold (haarAny (ArchimedeanUnitarySubgroup E n)) (haarAny (ArchimedeanUnipotentSubgroup E n)) (j := (ArchimedeanUnipotentSubgroup E n).subtype) continuous_subtype_val hβ.1 hβ.2
    (continuous_MI hκ t).measurable.enorm
  have c' : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  refine lt_of_le_of_lt (lintegral_mono (g := fun y => ‖(c : ℂ)⁻¹‖ₑ *
    (β y * ∫⁻ a : ArchimedeanUnipotentSubgroup E n, ‖ArchimedeanCoefficientProduct t (a.1 * y)‖ₑ ∂haarAny _)) fun y => ?_) ?_
  · dsimp only
    rw [mul_left_comm, ← inv_mul_cancel_left₀ c' (t.w y.1), ← h, enorm_mul]
    refine mul_le_mul_right (mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans_eq
      (lintegral_congr fun a => ?_)) _) _
    rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_inv, ψ.ps.nrm, inv_one, mul_one]
  · rw [lintegral_const_mul' _ _ enorm_ne_top]
    exact ENNReal.mul_lt_top enorm_lt_top (u.trans_lt (integrable_MI hκ t).2)
theorem w_W (hP : PlaceDecomposition ψ n) {m : UnitaryLift.BorelRadicalQuotientMeasure E n} [m.ν.IsMulRightInvariant] {φ : UnitaryLift.AdelicOddUnitary E n → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ UnitaryLift.ΓG E n, ∀ g, φ (γ * g) = φ g) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) {β} (hβ : IsArchimedeanBruhatFunction β) {h0} (hh : h0 ∈ FiniteAdelicSubgroup E n)
    (h : ∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (UnitaryLift.Wφ ψ m φ (y.1 * h0) * t.w y.1) ∂haarAny _ ≠ 0) :
    WhittakerL2Bounds.conv (haarAny (ArchimedeanUnitarySubgroup E n)) (ArchimedeanUnitarySubgroup E n).subtype (ArchimedeanCoefficientProduct t) φ ≠ 0 := fun z => h (by
  obtain ⟨c, c0, hw⟩ := w_I (σ0 := σ0) hP
  have c' : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have Wc : Continuous fun y : ArchimedeanUnitarySubgroup E n => UnitaryLift.Wφ ψ m φ (y.1 * h0) :=
    (W_cont hc hC).comp (continuous_subtype_val.mul continuous_const)
  have u := integral_unfolding_cutoff (haarAny (ArchimedeanUnitarySubgroup E n)) (haarAny (ArchimedeanUnipotentSubgroup E n)) (j := (ArchimedeanUnipotentSubgroup E n).subtype) continuous_subtype_val hβ.1 hβ.2
    (F := fun y => ArchimedeanCoefficientProduct t y * UnitaryLift.Wφ ψ m φ (y.1 * h0)) ((continuous_MI hκ t).mul Wc)
    ((integrable_MI hκ t).mul_bdd Wc.aestronglyMeasurable (.of_forall fun y => W_le hC))
  have e : ∀ y : ArchimedeanUnitarySubgroup E n, ∫ a : ArchimedeanUnipotentSubgroup E n, ArchimedeanCoefficientProduct t ((ArchimedeanUnipotentSubgroup E n).subtype a * y) * UnitaryLift.Wφ ψ m φ (((ArchimedeanUnipotentSubgroup E n).subtype a * y).1 * h0)
      ∂haarAny _ = c * (UnitaryLift.Wφ ψ m φ (y.1 * h0) * t.w y.1) := fun y => by
    rw [mul_left_comm, ← hw, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a => ?_)
    have := W_left (ψ := ψ) (m := m) hf (a := a.1.1) a.2 (y.1 * h0)
    simp only [Subgroup.coe_mul, mul_assoc, Subgroup.coe_subtype, this]; ring
  simp only [e, mul_left_comm _ (c : ℂ), integral_const_mul] at u
  refine (mul_eq_zero.1 (u.trans ?_)).resolve_left c'
  have := F_fin (m := m)
  have := sFinite_of_isFiniteMeasure (m.ν.restrict m.F)
  simp only [UnitaryLift.Wφ, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    have := congrFun z (u.1 * h0)
    simp only [← mul_assoc, integral_mul_const]
    refine mul_eq_zero_of_left (Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) this) _
    simp only [Subgroup.coe_subtype, mul_assoc, mul_comm_of_mem_Ginf_of_mem_finite y.2 hh]
  · refine ((integrable_MI hκ t).norm.mul_prod (integrable_const C)).mono'
      (((continuous_MI hκ t).comp continuous_fst).mul ((hc.comp ((continuous_subtype_val.comp continuous_snd).mul
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).mul
        (chi_cont.comp (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable (.of_forall fun p => ?_)
    simp only [Function.uncurry, norm_mul, ψ.ps.nrm, mul_one]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
open Classical in
theorem contains (hP : PlaceDecomposition ψ n) (hM : StMeas (unitaryDatumG E n)) {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ φ} (hσ : UnitaryLift.IsCusp m σ) (hφ : φ ∈ σ)
    (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) {β} (hβ : IsArchimedeanBruhatFunction β) {h0} (hh : h0 ∈ FiniteAdelicSubgroup E n)
    (h : ∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (UnitaryLift.Wφ ψ m φ (y.1 * h0) * t.w y.1) ∂haarAny _ ≠ 0) (x) :
    UnitaryLift.Contains m σ (σ0.re x) (archimedeanInclusion₂ x) := by
  have := m.haar
  have := (hM.2.2.2.1 m.μ m.haar).1
  have : m.ν.IsMulRightInvariant := (hM.2.2.2.2 (wG (wtB n)) (fun i => (unitaryDatumG E n).neg i) fun i j h => h).2 m.ν m.q.1
  have fin : m.μ m.D < ⊤ := (hM.2.2.2.1 m.μ m.haar).2.2 _ (hP.2.2.2.2.2.2.2.2.2.2.1 ▸ m.fd)
  have c2 := hσ.1.1 hφ
  have h1 := w_W hκ t hP c2.1 c2.2.1 hb.choose_spec hβ hh h
  have := unimod hSG (haarAny (UnitaryLift.RealOddUnitary n))
  refine ⟨_, WhittakerL2Bounds.conv_mem m.fd continuous_subtype_val.measurable (integrable_MI hκ t) (.of_bdd hb) hσ.1 hφ, ?_⟩
  have k := WhittakerL2Bounds.contains_abs WhittakerFunctionals.inSchurOrth m.fd fin (haarAny (UnitaryLift.RealOddUnitary n)) (haarAny (ArchimedeanUnitarySubgroup E n)) (ArchimedeanUnitarySubgroup E n).subtype
    continuous_subtype_val ((jCh x).codRestrict _ fun g => archimedeanComponentsHom_mem _) ((jCh_cont x).subtype_mk _)
    ((archimedeanProjection x).comp (ArchimedeanUnitarySubgroup E n).subtype) (fun z => complexComponent_placeEmbedding_self x z) (σ0.re x) (t.u x) (t.u' x)
    (by simpa [Mw] using WhittakerL2Bounds.int_conj ((ld hκ ⟨t.u', t.u', fun w => ⟨(t.kf w).2, (t.kf w).2⟩⟩ x).integrable_haar_of_decay (haarAny _)))
    (continuous_MI hκ t) (integrable_MI hκ t) (M' := fun y => ∏ w ∈ Finset.univ.erase x, Mw t w (archimedeanProjection w y.1))
    (fun y => (Finset.mul_prod_erase _ _ (Finset.mem_univ x)).symm) (fun z y => Finset.prod_congr rfl fun w hw => by
      show Mw t w (archimedeanProjection w (jCh x z * y.1)) = _
      rw [map_mul, complexComponent_placeEmbedding_ne (Finset.ne_of_mem_erase hw), one_mul]) c2.1 c2.2.1 hb h1
  simp only [jC_eq_jCh]
  exact k
end UnitaryConverseTheorem.UnipotentIntegralDecay
end
end
section
open NumberField MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker AdelicUnitaryBasics
open UnitaryLift (GG OddUnitaryBorelRadical OddFormMatrix EvenFormMatrix UnramifiedTraceCharacter Sigma0 archimedeanProjection pV archimedeanInclusion₂ ArchimedeanUnitarySubgroup FiniteAdelicSubgroup mG anisotropicDiagonalElement wG V)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem finiteAdelicSubgroup_closed : IsClosed (FiniteAdelicSubgroup E n : Set (UnitaryLift.AdelicOddUnitary E n)) := by
  have : (FiniteAdelicSubgroup E n : Set (UnitaryLift.AdelicOddUnitary E n)) = ⋂ w, {g | archimedeanProjection w g = 1} := Set.ext fun g => by simpa using mem_finiteAdelicSubgroup
  rw [this]; exact isClosed_iInter fun w => isClosed_eq (continuous_complexComponent₂ w) continuous_const
instance : LocallyCompactSpace (FiniteAdelicSubgroup E n) := locallyCompactSpace_closed_subgroup finiteAdelicSubgroup_closed
instance : IsTopologicalGroup (FiniteAdelicSubgroup E n) := inferInstance
instance : SecondCountableTopology (FiniteAdelicSubgroup E n) := inferInstance
instance : T2Space (FiniteAdelicSubgroup E n) := inferInstance
instance : BorelSpace (FiniteAdelicSubgroup E n) := inferInstance
instance : SFinite (haarAny (FiniteAdelicSubgroup E n)) := WhittakerL2Bounds.sFinite_haarAny
theorem prH (A B : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B]
  [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] :
  ((haarAny A).prod (haarAny B)).IsHaarMeasure := inferInstance
instance : ((haarAny (ArchimedeanUnitarySubgroup E n)).prod (haarAny (FiniteAdelicSubgroup E n))).IsHaarMeasure := prH _ _
abbrev FiniteAdelicGL₈ (E : Type) [Field E] [NumberField E] (n : ℕ) := GL (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem finitePart_eq_one_of_mem_Ginf {y : UnitaryLift.AdelicOddUnitary E n} (h : y ∈ ArchimedeanUnitarySubgroup E n) : (pF y.1 : FiniteAdelicGL₈ E n) = 1 := by
  rw [← archimedeanEmbedding_complexComponent h]; exact Units.ext (Matrix.ext fun a b => rfl)
theorem pF_mul_of_mem_Ginf {y : UnitaryLift.AdelicOddUnitary E n} (h : y ∈ ArchimedeanUnitarySubgroup E n) (z : UnitaryLift.AdelicOddUnitary E n) : (pF (y * z).1 : FiniteAdelicGL₈ E n) = pF z.1 := by
  rw [Subgroup.coe_mul, map_mul, finitePart_eq_one_of_mem_Ginf h, one_mul]
theorem matL_eq_matL_one_of_mem_finiteAdelicSubgroup {y : UnitaryLift.AdelicOddUnitary E n} (h : y ∈ FiniteAdelicSubgroup E n) : matL y.1 = matL (1 : GL (UnitaryLift.OddUnitaryIndex n) (AdeleRingProduct E)) :=
  funext fun a => funext fun b => Prod.ext (funext fun w => isEmptyElim w) (funext fun w =>
    (congrArg (fun g => UnitaryWhittaker.mat g a b) (mem_finiteAdelicSubgroup.1 h w)).trans (one_ap (eC w) a b).symm)
theorem exJ {U : Set (FiniteAdelicSubgroup E n)} (hU : U ∈ 𝓝 1) :
    ∃ J : Subgroup (FiniteAdelicGL₈ E n), IsOpen (J : Set (FiniteAdelicGL₈ E n)) ∧ ∀ h : FiniteAdelicSubgroup E n, pF h.1.1 ∈ J → h ∈ U := by
  rw [(IsInducing.subtypeVal.comp IsInducing.subtypeVal).nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
  let := LinearOrder.lift' (UnitaryLift.ixE n) (UnitaryLift.ixE n).injective
  obtain ⟨U', hU', hUV⟩ := mem_comap.1 (LocalHarmonicAnalysis.FlathNumberField.nhds_L hV)
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := Fin 1)
  obtain ⟨J, Jo, hJ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_J (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) h2
  exact ⟨J, Jo, fun h hh => hVU (hUV (e1 ⟨Set.mem_of_eq_of_mem (matL_eq_matL_one_of_mem_finiteAdelicSubgroup h.2) (mem_of_mem_nhds h1), hJ hh⟩))⟩
theorem fix_co {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (σ : URep G) (u u' : σ.E)
    {α : G → ℂ} (αc : Continuous α) (hs : HasCompactSupport α) (h : ∫ y, α y • σ.ρ y u ∂haarAny G = u) (g) :
    ∫ y, starRingEnd ℂ (α y) * starRingEnd ℂ (σ.co u u' (g * y)) ∂haarAny G = starRingEnd ℂ (σ.co u u' g) := by
  have i : Integrable (fun y => α y • σ.ρ y u) (haarAny G) :=
    (αc.smul (σ.cont _)).integrable_of_hasCompactSupport hs.smul_right
  have := integral_inner (𝕜 := ℂ) i (σ.ρ g⁻¹ u')
  rw [h] at this
  simp only [inner_smul_right, WhittakerL2Bounds.inner_inv, ← WhittakerL2Bounds.rho_mul] at this
  simp only [← map_mul, integral_conj, URep.co, this]
theorem supp_cpt {A : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n → ℂ} (As : ∀ x, HasCompactSupport (A x)) {W : Set (FiniteAdelicSubgroup E n)} (hW : IsCompact W)
    {J0 : Subgroup (FiniteAdelicGL₈ E n)} (hJ : ∀ h : FiniteAdelicSubgroup E n, pF h.1.1 ∈ J0 → h ∈ W) :
    HasCompactSupport fun g : UnitaryLift.AdelicOddUnitary E n => (∏ x, A x (archimedeanProjection x g)) * (J0 : Set (FiniteAdelicGL₈ E n)).indicator (1 : FiniteAdelicGL₈ E n → ℂ) (pF g.1) := by
  have c : Continuous fun p : (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) × FiniteAdelicSubgroup E n => archimedeanComponentsHom p.1 * p.2.1 :=
    (continuous_archimedeanEmbedding₅.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  refine .intro (((isCompact_univ_pi fun x => (As x).isCompact).prod hW).image c) fun g hg => not_not.1 fun h => hg ?_
  refine ⟨(fun x => archimedeanProjection x g, ⟨_, fP_mem g⟩), ⟨fun x _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) x (Finset.mem_univ x)), hJ _ ?_⟩, mul_inv_cancel_left _ _⟩
  have := pF_mul_of_mem_Ginf (inv_mem (archimedeanComponentsHom_mem fun x => archimedeanProjection x g)) g
  exact Set.mem_of_eq_of_mem this (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h))
theorem exA (t : ArchimedeanTestVectors σ0) (x) : ∃ (A : UnitaryLift.RealOddUnitary n → ℂ) (a : (UnitaryLift.OddUnitaryIndex n → UnitaryLift.OddUnitaryIndex n → ℂ) → ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ (∀ g, A g = a fun i j => UnitaryWhittaker.mat g i j) ∧ Continuous A ∧ HasCompactSupport A ∧
    ∀ g, ∫ y, A y * Mw t x (g * y) ∂haarAny _ = Mw t x g := by
  obtain ⟨α, a, ha, e, hs, -, -, h⟩ := unitaryGroup_kFinite_fixed_by_testFunction hSG (haarAny _) inferInstance (σ0.re x) Unit (fun _ => t.u x)
    (fun _ => (t.kf x).1) _ univ_mem
  have αc : Continuous α := by
    rw [funext e]; exact ha.continuous.comp (mat_emb hSG).continuous
  refine ⟨fun g => starRingEnd ℂ (α g), fun M => starRingEnd ℂ (a M), Complex.conjCLE.contDiff.comp ha,
    fun g => congrArg _ (e g), Complex.continuous_conj.comp αc, hs.comp_left (map_zero _), fix_co _ _ _ αc hs (h ())⟩
theorem w_fix (hκ : MM (UnitaryLift.OddUnitaryIndex n) ≤ κ) (t : ArchimedeanTestVectors σ0) (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (J : Subgroup (FiniteAdelicSubgroup E n))
    (Jo : IsOpen (J : Set (FiniteAdelicSubgroup E n))) : ∃ α ∈ UnitaryTestFunctions _, ∀ F : UnitaryLift.AdelicOddUnitary E n → ℂ, Continuous F →
    (∀ g, ∀ y ∈ ArchimedeanUnitarySubgroup E n, F (g * y) = F g) → (∀ g, ∀ j ∈ J, F (g * j.1) = F g) →
    LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α (t.w * F) = t.w * F := by
  have := m.haar
  choose A a ha e Ac As hA using exA t
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : FiniteAdelicSubgroup E n)
  obtain ⟨J0, J0o, hJ⟩ := exJ (inter_mem (Jo.mem_nhds J.one_mem) W1)
  obtain ⟨c1, p1, h1, -⟩ := transp (eProd (E := E) (n := n)) ((haarAny _).prod (haarAny _)) m.μ
  obtain ⟨c2, p2, h2, -⟩ := transp (eInf (E := E) (n := n)) (Measure.pi fun _ => haarAny _) (haarAny _)
  let b : FiniteAdelicGL₈ E n → ℂ := (J0 : Set (FiniteAdelicGL₈ E n)).indicator 1
  let T : Set (FiniteAdelicSubgroup E n) := (fun h => pF h.1.1) ⁻¹' J0
  have To : IsOpen T := J0o.preimage ((glMap_cont (f := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd).comp
    (continuous_subtype_val.comp continuous_subtype_val))
  have v0 : 0 < (haarAny (FiniteAdelicSubgroup E n)).real T := ENNReal.toReal_pos
    (To.measure_ne_zero _ ⟨1, show pF (1 : GL _ (AdeleRingProduct E)) ∈ J0 by rw [map_one]; exact one_mem _⟩)
    ((measure_mono fun h hh => (hJ h hh).2).trans_lt hW.measure_lt_top).ne
  have hv : ∫ h : FiniteAdelicSubgroup E n, b (pF h.1.1) ∂haarAny _ = (haarAny (FiniteAdelicSubgroup E n)).real T := by
    exact (integral_indicator_const (μ := haarAny (FiniteAdelicSubgroup E n)) (1 : ℂ) To.measurableSet).trans (by simp)
  set v := (haarAny (FiniteAdelicSubgroup E n)).real T
  let α : UnitaryLift.AdelicOddUnitary E n → ℂ := fun g => (∏ x, A x (archimedeanProjection x g)) * b (pF g.1)
  refine ⟨((c1 * c2 * v : ℝ) : ℂ)⁻¹ • α, Submodule.smul_mem _ _ (Submodule.subset_span ⟨supp_cpt As hW fun h hh => (hJ h hh).2,
    fun M => ∏ x, a x fun i j => (M i j).2 x, b, contDiff_prod fun x _ => (ha x).comp (by fun_prop),
    (LocallyConstant.charFn ℂ ⟨J0.isClosed_of_isOpen J0o, J0o⟩).isLocallyConstant, fun g => by simp only [α, e]; rfl⟩),
    fun F _ F1 F2 => funext fun g => ?_⟩
  · have k : ∀ p : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n, α (eProd p) * (t.w * F) (g * eProd p) =
        F g * ((∏ x, A x (archimedeanProjection x p.1.1) * ww t x (archimedeanProjection x g * archimedeanProjection x p.1.1)) * b (pF p.2.1.1)) := fun p => by
      simp only [α, eProd_apply, pF_mul_of_mem_Ginf p.1.2, Pi.mul_apply, w_eq, map_mul, mem_finiteAdelicSubgroup.1 p.2.2, mul_one,
        Finset.prod_mul_distrib]
      by_cases hp : pF p.2.1.1 ∈ J0
      · rw [← mul_assoc g, F2 _ _ (hJ _ hp).1, F1 _ _ p.1.2]; ring
      · simp [b, hp]
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [h1]
    simp only [k]
    rw [integral_const_mul, integral_prod_mul (fun y : ArchimedeanUnitarySubgroup E n => ∏ x, A x (archimedeanProjection x y.1) * ww t x (archimedeanProjection x g * archimedeanProjection x y.1))
      (fun h : FiniteAdelicSubgroup E n => b (pF h.1.1)), hv, h2]
    simp only [complexComponent_eInf]
    rw [integral_fintype_prod_eq_prod (fun x y => A x y * ww t x (archimedeanProjection x g * y))]
    simp only [ww, (ld hκ t _).fix _ (Ac _) (As _) (hA _)]
    have := p1.ne'; have := p2.ne'; have := v0.ne'
    rw [Pi.mul_apply, w_eq]
    simp only [ww]
    push_cast
    have : (c1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
    have : (c2 : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
    have : (v : ℂ) ≠ 0 := by exact_mod_cast v0.ne'
    field_simp
end UnitaryConverseTheorem.UnipotentIntegralDecay
end
end
section
open NumberField MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay
open SymplecticTransfer UnitaryWhittaker AdelicUnitaryBasics
open UnitaryLift (GG OddUnitaryBorelRadical OddFormMatrix EvenFormMatrix UnramifiedTraceCharacter Sigma0 archimedeanProjection pV archimedeanInclusion₂ ArchimedeanUnitarySubgroup FiniteAdelicSubgroup mG anisotropicDiagonalElement wG V)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {σ0 : UnitaryLift.Sigma0 ψ n κ}
end UnitaryConverseTheorem.UnipotentIntegralDecay
namespace UnitaryConverseTheorem
open UnitaryWhittaker UnipotentIntegralDecay UnipotentIntegralDecay.AdelicUnitaryBasics
theorem t34 : UnitaryWhittaker.WhittakerVectorBoundAll := by
  intro hB _ _ E _ _ _ n κ ψ m σ0 ℒ hU hn hG _ κ' h
  rw [← MM_IG_eq] at h
  have M0 := MM_index_pos (ι := UnitaryLift.OddUnitaryIndex n)
  have k0 : 0 ≤ n * |κ'| := by positivity
  have hκ : MM (UnitaryLift.OddUnitaryIndex n) ≤ κ := by linarith
  have hP := hG.1
  refine ⟨ex_w, fun t => ⟨⟨w_cont hκ t, fun g g' e _ => by simp only [w_eq, e], fun ν hν e g =>
    w_eqv hκ t hP hν (mem_Ginf_iff_finiteComponent_eq_one.2 fun v => e ⟨v, by simp⟩) g, w_inf t h, by simp⟩,
    fun ν a b g => w_eqv hκ t hP a b g, w_L1 hκ t hP, w_fix hκ t m, fun σ φ β hσ hφ hβ h0 hh hne x => ?_⟩⟩
  exact contains hκ t hP (hB.2.2.2.1 E _ _ (unitaryDatumG E n) hU) hσ hφ.1
    ((hG.2.2.2.1 σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1 hβ hh hne x
end UnitaryConverseTheorem
end
end
