import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FinitePlaceBound

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology GeneralLinearForms.Main.Top
open MeasureTheory hiding integral
open GeneralLinearForms.LocalZetaFunction (eulerPolynomial₃ PrincipalCongruenceSubgroup₉ HasLevelAlong IsCongruenceBiInvariant LocalMatrixIntegral restrictToDetValuation qe ConjTransposeFourierTransform LocalMatrixFourierTransform₂ TA tc Rep LevelPartOfTranslateSpan)
open GeneralLinearForms.GodementJacquet (LocalGodementJacquetZeta TsF ex0 muM)
open RamanujanSelberg (finitePlaceEmbedding)
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.WhittakerRays (InCuspidalClass HasRationalZetaIntegral)
open GeneralLinearForms.Proofs₂.PoleOrderIdentity Polynomial
open scoped Classical ENNReal ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}

theorem rho_zero (H : St_haar E) (ψ : GA r E → ℂ) : rho (0 : LocalGeneralLinear₂ r v → ℂ) ψ = 0 := funext fun g => by
  rw [rho, H.int]; simp only [Pi.zero_apply, zero_mul, integral_zero]

theorem rho_zero' (H : St_haar E) (y : LocalGeneralLinear₂ r v → ℂ) : rho y (0 : GA r E → ℂ) = 0 := funext fun g => by
  rw [rho, H.int]; simp only [Pi.zero_apply, mul_zero, integral_zero]

theorem sum_eval (Y : ℤ →₀ GA r E → ℂ) (X : ℂ) (g : GA r E) : (Y.sum fun e y => X ^ e • y) g = ∑' e, X ^ e * Y e g := by
  rw [Finsupp.sum, Finset.sum_apply, tsum_eq_sum (s := Y.support) fun e he => by rw [Finsupp.notMem_support_iff.1 he]; simp]
  rfl

theorem fin_eval (Y : ℤ →₀ GA r E → ℂ) (g : GA r E) : (Function.support fun e => Y e g).Finite :=
  Y.support.finite_toSet.subset fun e he => Finsupp.mem_support_iff.2 fun h => he (by simp [h])

theorem isLocalZetaExpansion_unique {β : Multiset ℂ} {Ψ : Mv r v → ℂ} {ψ : GA r E → ℂ} {Y Y' : ℤ →₀ GA r E → ℂ} (h : IsLocalZetaExpansion β Ψ ψ Y) (h' : IsLocalZetaExpansion β Ψ ψ Y') : Y = Y' := by
  ext e g
  refine congrFun (laurent_coeff_eq_of_infinite (fin_eval Y g) (fin_eval Y' g) (infinite_image_normNegPow (v := v) r) ?_) e
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨x0, x1⟩ := normNegPow_ne_zero_and_norm_mul_le_one (v := v) (r := r) hs
  exact ⟨x0, by rw [← sum_eval, ← sum_eval, ← h _ x0 x1, ← h' _ x0 x1]⟩

theorem tsum_rho_yk_eq_pol_mul_zl_one (H : St_haar E) (pos : 0 < r) (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) {X : ℂ} (hX0 : X ≠ 0) (hX : ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1)
    {ψ : GA r E → ℂ} (hψ : Bc ψ) (g : GA r E) : ∑' e : ℤ, X ^ e * rho (yk β Ψ e) ψ g = pol β X * zl 1 Ψ X ψ g := by
  obtain ⟨c, B, hB⟩ := hψ
  simp only [zl, zpow_one]
  exact (hasSum_normalizedZetaCoeff H pos β h hX0 hX (F := fun x => ψ (g * matrixAt v x)) (c.comp' (continuous_const.mul continuous_matrixAt)) fun _ => hB _).tsum_eq

theorem tsum_inverse_kernel_action_eq_eulerPoly_mul_zeta (H : St_haar E) (pos : 0 < r) (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) {X : ℂ} (hX0 : X ≠ 0) (hX : ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1)
    {ψ : GA r E → ℂ} (hψ : Bc ψ) (g : GA r E) : ∑' e : ℤ, X ^ e * rho (fun x => yk β Ψ e x⁻¹) ψ g = pol β X * zl (-1) Ψ X ψ g := by
  obtain ⟨c, B, hB⟩ := hψ
  simp only [zl, _root_.zpow_neg_one, rho, ← int_inv H _ fun x => ψ (g * matrixAt v x)]
  exact (hasSum_normalizedZetaCoeff H pos β h hX0 hX (F := fun x => ψ (g * matrixAt v x⁻¹)) (c.comp' (continuous_const.mul (continuous_matrixAt.comp' continuous_inv))) fun _ => hB _).tsum_eq

theorem isBoundedContinuous_of_inClass {α : Place E → Fin r → ℂ} {ψ : GA r E → ℂ} (h : InClass α ψ) : Bc ψ := let ⟨⟨_, h⟩, _⟩ := h; ⟨h.1.1, h.1.2⟩

theorem truncatedLocalMatrixCharacter_zero₃ (x : Mv r v) : truncatedLocalMatrixCharacter v 0 x = if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0 := by
  simp [truncatedLocalMatrixCharacter, pi_norm_le_iff_of_nonneg zero_le_one]

theorem uk_localMatrixCharacter_zero_neg (e : ℕ) (x : LocalGeneralLinear₂ r v) : uk (truncatedLocalMatrixCharacter v 0) (0 - e) x = if e = 0 then (maximalCompact r v : Set (LocalGeneralLinear₂ r v)).indicator 1 x else 0 := by
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  have : IsUltrametricDist (Loc v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement E).nrm v x).2.2 y).2
  simp only [uk, truncatedLocalMatrixCharacter_zero₃, ord_iff' (det_ne x), Set.indicator, SetLike.mem_coe, FinitePlaceFourierBounds.mem_K, zero_sub, neg_neg, zpow_natCast]
  by_cases h1 : ∀ a b, ‖x.1 a b‖ ≤ 1
  · have h2 := GeneralLinearForms.Proofs₂.LocalIntegralSeriesExpansion.norm_det_le_pow_of_ultrametric x.1 1 zero_le_one h1
    rw [one_pow] at h2
    rw [if_pos (show ∀ a b, ‖of.symm x.1 a b‖ ≤ 1 from h1)]
    by_cases he : e = 0
    · subst he
      by_cases h3 : ‖x.1.det‖ = 1
      · rw [if_pos (by rw [h3, pow_zero]), if_pos rfl, if_pos ⟨h1, h3⟩, h3]; simp
      · rw [if_neg (by rwa [pow_zero]), if_pos rfl, if_neg fun h => h3 h.2]
    · rw [if_neg he, if_neg (h2.trans_lt (one_lt_pow₀ hq he)).ne]
  · rw [if_neg (show ¬∀ a b, ‖of.symm x.1 a b‖ ≤ 1 from h1), if_neg (c := _ ∧ _) fun h => h1 h.1]; simp

theorem rho_unit (H : St_haar E) (β : Multiset ℂ) {ψ : GA r E → ℂ} (h : IsUnramified v ψ) (g : GA r E) : rho (yk β (truncatedLocalMatrixCharacter v 0) 0) ψ g = ψ g := by
  have : (fun x : LocalGeneralLinear₂ r v => yk β (truncatedLocalMatrixCharacter v 0) 0 x * ψ (g * matrixAt v x)) = (maximalCompact r v : Set (LocalGeneralLinear₂ r v)).indicator fun _ => ψ g := by
    funext x
    rw [yk, Finset.sum_eq_single 0 (fun i _ hi => by rw [uk_localMatrixCharacter_zero_neg, if_neg hi, mul_zero]) (by simp), uk_localMatrixCharacter_zero_neg, if_pos rfl, coeff_zero_eq_eval_zero, eulerPolynomial_eval_zero, one_mul]
    by_cases hx : x ∈ (maximalCompact r v : Set (LocalGeneralLinear₂ r v))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h x hx g]; simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [rho, this, H.int, integral_indicator_const _ FinitePlaceFourierBounds.meas_K, Measure.real, H.one]
  simp

variable [AdeleTopologyProperties E]

theorem isLocal (H : St_haar E) (Hc : St_class E) (pos : 0 < r) {α : Place E → Fin r → ℂ} {β : Multiset ℂ} {κ : ℂ} {δ : ℤ} (h0 : 0 ∉ β)
    (hr : β.card ≤ r ∧ ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v) (hκ : κ ≠ 0) (hE : ∀ (Ψ : Mv r v → ℂ) ψ, IsStep Ψ → InClass α ψ → Eqn β κ δ Ψ ψ) :
    IsLocal v α β fun X => κ * X ^ δ * pol (β.map conj) (pnorm v * X)⁻¹ := by
  have ker : ∀ Ψ : Mv r v → ℂ, IsStep Ψ → ∃ Y : ℤ →₀ LocalGeneralLinear₂ r v → ℂ, (∀ e, IsStep (Y e)) ∧ ∀ ψ, InClass α ψ → ∀ e, rho (Y e) ψ = rho (yk β Ψ e) ψ := fun Ψ h => by
    obtain ⟨e₀, h1⟩ := exists_yk_eq_zero_of_lt h
    obtain ⟨e₁, h2⟩ := exists_yk_eq_zero_of_lt (isStep_fourier_and_biinvariant h).1
    refine ⟨Finsupp.onFinset (Finset.Icc e₀ (δ - e₁)) (fun e => if e ≤ δ - e₁ then yk β Ψ e else 0) fun e he => ?_, fun e => ?_, fun ψ hψ e => ?_⟩
    · split_ifs at he with h3
      · exact Finset.mem_Icc.2 ⟨by_contra fun h4 => he (h1 β e (not_le.1 h4)), h3⟩
      · exact absurd rfl he
    · rw [Finsupp.onFinset_apply]
      split_ifs
      exacts [isStep_normalizedZetaCoeff β h e, step_zero]
    · rw [Finsupp.onFinset_apply]
      split_ifs with h3
      · rfl
      · funext g
        rw [hE Ψ ψ h hψ e g, h2 _ (δ - e) (by omega), rho_zero H]
        exact (mul_eq_zero_of_right _ (congrFun (rho_zero H ψ) g)).symm
  have poly : ∀ (Ψ : Mv r v → ℂ) ψ, IsStep Ψ → InClass α ψ → ∃ Y, IsLocalZetaExpansion β Ψ ψ Y ∧ ∀ e, Y e = rho (yk β Ψ e) ψ := fun Ψ ψ h hψ => by
    obtain ⟨Y, -, hY⟩ := ker Ψ h
    refine ⟨Y.mapRange (rho · ψ) (rho_zero H ψ), fun X x0 x1 => funext fun g => ?_, fun e => hY ψ hψ e⟩
    rw [sum_eval]
    simp only [Finsupp.mapRange_apply, hY ψ hψ]
    exact (tsum_rho_yk_eq_pol_mul_zl_one H pos β h x0 x1 (isBoundedContinuous_of_inClass hψ) g).symm
  have val : ∀ (Ψ : Mv r v → ℂ) ψ X g, IsStep Ψ → InClass α ψ → yl β Ψ X ψ g = ∑' e, X ^ e * rho (yk β Ψ e) ψ g := fun Ψ ψ X g h hψ => by
    obtain ⟨Y, h1, h2⟩ := poly Ψ ψ h hψ
    rw [yl, isLocalZetaExpansion_unique (Classical.epsilon_spec ⟨Y, h1⟩) h1, sum_eval]
    simp only [h2]
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  refine ⟨hr, fun Ψ ψ h hψ => ?_, fun Ψ h => ?_, fun ψ b X hψ hb => funext fun g => ?_, ⟨κ, δ, hκ, fun _ _ => rfl⟩, fun Ψ ψ X h hψ hX => funext fun g => ?_⟩
  · obtain ⟨Y, h1, h2⟩ := poly Ψ ψ h hψ
    exact ⟨Y, h1, fun e => h2 e ▸ (Hc.loc r α v _ ψ (isStep_normalizedZetaCoeff β h e) hψ).1⟩
  · obtain ⟨Y, h1, h2⟩ := ker Ψ h
    refine ⟨Y, h1, fun ψ X g hψ => ?_⟩
    rw [val Ψ ψ X g h hψ]
    simp only [← h2 ψ hψ]
    exact tsum_eq_sum fun e he => by rw [Finsupp.notMem_support_iff.1 he, rho_zero H]; simp
  · have h := FinitePlaceFourierBounds.isStep_localMatrixCharacter (v := v) (0 : Grand.Edge.Mat r r E)
    rw [val _ ψ X g h hψ, tsum_eq_single 0, rho_unit H β hb.1, zpow_zero, one_mul]
    intro e he
    refine mul_eq_zero_of_right _ ?_
    by_cases hψ0 : ψ = 0
    · rw [hψ0, rho_zero' H]; rfl
    obtain ⟨Y, -, h2⟩ := poly _ ψ h hψ
    have fin := fin_eval Y g
    simp only [h2] at fin
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility E r v).1
    obtain ⟨c, B, hB⟩ := isBoundedContinuous_of_inClass hψ
    have hs := sat_of hb
    obtain ⟨V, σ, -, hz⟩ := s_SphericalZetaIntegral_St_ztS E r v ϖ (mu v) 0 ψ _ pos hϖ ⟨c, B, fun g => by simpa using hB g⟩ hs (sat_ne hs hψ0)
    refine const_of fin h0 (sat_ne hs hψ0) (hr.1.trans hs.1.ge) (c := V / vW r v * ψ g) (infinite_image_normNegPow (v := v) (max σ r)) ?_ e he
    rintro _ ⟨s, hs', rfl⟩
    obtain ⟨x0, x1⟩ := normNegPow_ne_zero_and_norm_mul_le_one (v := v) (r := r) ((le_max_right _ _).trans_lt hs')
    refine ⟨x0, ?_⟩
    have k : pol _ _ * _ = _ := hz s ((le_max_left _ _).trans_lt hs') g
    rw [← _root_.funext truncatedLocalMatrixCharacter_zero₃, zetaIntegral_eq_mul_localZeta H] at k
    rw [tsum_rho_yk_eq_pol_mul_zl_one H pos β h x0 x1 (isBoundedContinuous_of_inClass hψ)]
    have := vW_ne_zero (r := r) (v := v) H
    field_simp
    linear_combination pol β (GeneralLinearForms.SatakeSystemBackground.qs v s) * k
  · have hq0 : (0 : ℝ) < pnorm v := by linarith
    have x0 : X ≠ 0 := norm_pos_iff.1 ((pow_pos hq0 r).trans_le hX)
    have q0 : (pnorm v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have qq : (RamanujanSelberg.q v : ℂ) = pnorm v := rfl
    have e1 : ∀ e, rho (yk β Ψ e) ψ g = _ := fun e => hE Ψ ψ h hψ e g
    rw [val Ψ ψ X g h hψ]
    simp only [e1, qq]
    rw [reidx (fun e => rho (fun x => yk (β.map conj) (ft Ψ) e x⁻¹) ψ g) x0 q0, tsum_inverse_kernel_action_eq_eulerPoly_mul_zeta H pos _ (isStep_fourier_and_biinvariant h).1 (inv_ne_zero (mul_ne_zero q0 x0)) ?_ (isBoundedContinuous_of_inClass hψ),
      Pi.smul_apply, smul_eq_mul, mul_assoc (κ * X ^ δ)]
    rw [norm_inv, norm_mul, Complex.norm_natCast, inv_mul_le_iff₀ (mul_pos hq0 (norm_pos_iff.2 x0)), mul_one]
    exact hX.trans (le_mul_of_one_le_left (norm_nonneg _) hq.le)

theorem roots {f : RamanujanSelberg.Form E} (hf : GeneralLinearForms.SatakeSystemBackground.Eigen f) (v : Place E) : ∃ β : Multiset ℂ, (0 ∉ β ∧ ∃ o, HasRationalZetaIntegral v f o ∧ ∀ z ≠ 0, β.count z = (o z).toNat) ∧
    β.card ≤ f.n ∧ ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v := by
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 E v f hf
  obtain ⟨l, p, l0, -, ll, -, h⟩ := s_WhittakerRays_St_o4 E v f o ho hf
  have hq : (1 : ℝ) < RamanujanSelberg.q v := by have : (2 : ℝ) ≤ RamanujanSelberg.q v := q_two v; linarith
  have q0 : (RamanujanSelberg.q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : RamanujanSelberg.q v ≠ 0)
  set β : Multiset ℂ := (l : Multiset ℂ) - ((l : Multiset ℂ).map (· * (RamanujanSelberg.q v : ℂ)) + p)
  have le : β ≤ l := Multiset.sub_le_self _ _
  have b0 : 0 ∉ β := fun h => l0 (by simpa using Multiset.mem_of_le le h)
  have hc : ∀ z ≠ 0, β.count z = (o z).toNat := fun z hz => by
    have := Multiset.count_map_eq_count' (· * (RamanujanSelberg.q v : ℂ)) (l : Multiset ℂ) (mul_left_injective₀ q0) (z / RamanujanSelberg.q v)
    simp only [div_mul_cancel₀ _ q0] at this
    rw [Multiset.count_sub, Multiset.count_add, this, h z hz, Multiset.coe_count, Multiset.coe_count]
    omega
  refine ⟨β, ⟨b0, o, ho, hc⟩, (Multiset.card_le_card le).trans (by simpa using ll), fun z hz => ?_⟩
  have z0 : z ≠ 0 := fun e => b0 (e ▸ hz)
  have h1 := Multiset.count_pos.2 hz
  rw [hc z z0] at h1
  have h2 := s_WhittakerRays_St_half E v f z ((s_WhittakerRays_St_o1 E v f o hf ho z z0).1.1 (by omega))
  rw [GeneralLinearForms.SatakeSystemBackground.ht, div_lt_iff₀ (Real.log_pos hq)] at h2
  refine (Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 z0) 2) (by linarith : 0 < RamanujanSelberg.q v)).1 ?_
  rw [Real.log_pow]; push_cast; linarith

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory

open GeneralLinearForms.Arcs.LocalZetaIntegralTheory in
theorem GeneralLinearForms.Arcs.s_local {E : Type} [Field E] [NumberField E] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties E] (H : St_haar E) (Hc : St_class E) : St_local E := by
  intro r pos α φ hφ h0
  have h := cusp_of hφ h0
  have he : ∀ᶠ v in Filter.cofinite, ∃ b, RamanujanSelberg.Sat v φ b := (sat_ae hφ).mono fun v hv => ⟨_, hv⟩
  choose β h1 h2 using roots (f := ⟨r, pos, φ, h⟩) he
  refine ⟨h, β, he, h1, fun v => ?_⟩
  obtain ⟨b0, o, ho, hc⟩ := h1 v
  obtain ⟨κ, δ, hκ, hE⟩ := eqn_all H (f := ⟨r, pos, φ, h⟩) (cl_of pos hφ h hφ h0) ho b0 hc
  refine ⟨_, isLocal H Hc pos b0 (h2 v) hκ (δ := δ) fun Ψ ψ hΨ hψ => ?_⟩
  by_cases hψ0 : ψ = 0
  · intro e g
    rw [hψ0, rho_zero' H, rho_zero' H]; simp
  · exact hE Ψ ψ hΨ (cl_of pos hφ h hψ hψ0)
