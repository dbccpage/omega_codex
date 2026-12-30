import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Defs
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

lemma test_mono {H b : ℝ} {r r' : ℕ} (hr : r' ≤ r) {η : ℝ → ℂ} (h : Test H r b η) : Test H r' b η :=
  ⟨h.1.of_le (by exact_mod_cast hr), h.2.1, fun k hk ν => h.2.2 k (hk.trans hr) ν⟩

lemma adm_mono {B : Base} {W : TowerWithFamilies B} {i : W.Fam} {Y : Set (Option B.Form)} {n₀ r r' : ℕ} (hr : r' ≤ r)
    {vdm : Bool} {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ}
    (h : Adm W i Y n₀ r vdm ψ η j) : Adm W i Y n₀ r' vdm ψ η j :=
  ⟨h.1, h.2.1, h.2.2.1, fun a => ⟨(h.2.2.2 a).1, (h.2.2.2 a).2.1, test_mono hr (h.2.2.2 a).2.2⟩⟩

lemma integral_apply_eq_finsum_coeff (hA : MeanValueSeriesProperties.MeanValueBasicProperties) {B : Base} (c : Consts) (W : TowerWithFamilies B) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (e₂ : ℝ) {U : Type}
    [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ) (L : ℝ) (hF : CoefficientwiseIntegralClaims.Fam m G a L) (z : W.Pt i) :
    coefficientwiseIntegralV W c i e₂ m G a z =
      ∑ᶠ μ : B.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) * MvPowerSeries.coeff μ (QuadraticExpSeries (WeightExpansionGrouping.ell W c i e₂ z)) := by
  have hfin : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ L}.Finite := ((hA.1 B.toPlaces hAx).2.1 L).2
  have hsub : ∀ μ : B.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) ≠ 0 → μ ∈ hfin.toFinset := by
    intro μ hμ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hlt
    exact hμ (hF.2.2.2 μ (lt_of_not_ge hlt))
  unfold coefficientwiseIntegralV
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, V0, (hA.2.1 B.toPlaces ℂ).2.2.2.2 (W.Pt i) _ μ z]
    rfl
  · intro μ hμ
    refine hsub μ fun h0 => hμ ?_
    simp [h0]
  · intro μ hμ
    refine hsub μ fun h0 => hμ ?_
    simp [h0]

lemma weight_eq_prod_mul_weightTimesExponential {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
    (η : Fin h → ℝ → ℂ) (j : ℤ) (c : Consts) (e₂ e₄ s : ℝ) (ζ : ℝ → ℂ) (z : W.Pt i) (u : ℂ) (t : A9.LineParameters h) :
    A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * WeightExpansionGrouping.TruncatedThetaExponential W c i ψ e₂ s z u t =
      ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat ζ (A9.lυ W i u t) * (∏ k, hat (η k) (A9.lz W i t k)) *
        kk (A9.lα W i t) * WeightExpansionGrouping.WeightTimesExponential W c i vdm ψ j e₂ e₄ s z u t) := by
  simp only [A9.KernelLineWeight, A9.kz, WeightExpansionGrouping.WeightTimesExponential, Finset.prod_mul_distrib]
  ring

lemma lz0 {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (t : A9.LineParameters h) : CoefficientwiseIntegralClaims.lz W i 0 t = A9.lz W i t := by
  funext a
  simp only [CoefficientwiseIntegralClaims.lz, A9.lz, mul_zero, zero_add]

lemma weightIntegralAt_zero {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
    (η : Fin h → ℝ → ℂ) (j : ℤ) (e₄ : ℝ) (ζ : ℝ → ℂ) (u : ℂ) :
    SelectionFamilyTruncation.QGz W i vdm ψ η j 0 e₄ ζ u = A9.KernelLineWeight W i vdm ψ η j e₄ ζ u := by
  funext t
  simp only [SelectionFamilyTruncation.QGz, A9.KernelLineWeight, CoefficientwiseIntegralClaims.lυ, A9.lυ, lz0, CoefficientwiseIntegralClaims.lα, A9.lα, zero_add, mul_zero]

lemma th0 {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (u : ℂ) :
    CoefficientwiseIntegralClaims.Θ W i ψ 0 u = fun t => A9.Θφ W i u t + A9.Θψ W i ψ u t := by
  funext t
  simp only [CoefficientwiseIntegralClaims.Θ, CoefficientwiseIntegralClaims.Θφ, CoefficientwiseIntegralClaims.Θψ, A9.Θφ, A9.Θψ, CoefficientwiseIntegralClaims.lυ, A9.lυ, lz0, CoefficientwiseIntegralClaims.lα, A9.lα, zero_add, mul_zero]

theorem qAsm_of_rep (hR : WeightExpansionGrouping.WeightExpansionReduction) : SelectionFamilyTruncation.WeightFactorizationReduction := by
  intro hT hSel hFam hTr hT'
  unfold N6b.KernelFactorization A9.Order
  intro B c Y p hA hY hCl
  obtain ⟨f₂, hf₂⟩ := hR hT B c Y p hA hY hCl
  obtain ⟨g₂, hg₂⟩ := hFam B c Y p hA hY hCl
  refine ⟨max f₂ g₂, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, hf₃⟩ := hf₂ e₂ (le_of_max_le_left he₂)
  obtain ⟨g₃, hg₃⟩ := hg₂ e₂ (le_of_max_le_right he₂)
  refine ⟨max f₃ g₃, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, hf₄⟩ := hf₃ e₃ (le_of_max_le_left he₃)
  obtain ⟨g₄, hg₄⟩ := hg₃ e₃ (le_of_max_le_right he₃)
  refine ⟨max f₄ g₄, fun e₄ he₄ => ?_⟩
  obtain ⟨r₁, N₁, hr₁⟩ := hf₄ e₄ (le_of_max_le_left he₄)
  obtain ⟨r₂, N₂, hr₂⟩ := hg₄ e₄ (le_of_max_le_right he₄)
  refine ⟨max (max r₁ r₂) 2, max N₁ N₂, fun W hN hAx => ?_⟩
  obtain ⟨C', K, T₁, hK, hRW⟩ := hr₁ W (le_of_max_le_left hN) hAx
  obtain ⟨K₂, T₂, -, hFW⟩ := hr₂ W (le_of_max_le_right hN) hAx
  refine ⟨C', K, max (max T₁ T₂) (Real.exp 2), hK, fun i hTi vdm ψ η j hAdm z => ?_⟩
  have hr1 : r₁ ≤ max (max r₁ r₂) 2 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr2 : r₂ ≤ max (max r₁ r₂) 2 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr3 : 2 ≤ max (max r₁ r₂) 2 := le_max_right _ _
  have hT1 : T₁ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi
  have hT2 : T₂ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi
  have hTe : Real.exp 2 ≤ W.T i := le_trans (le_max_right _ _) hTi
  obtain ⟨S, R, hwin, hbd, s₀, hs⟩ := hRW i hT1 vdm ψ η j (adm_mono hr1 hAdm) z
  refine ⟨S, R, hwin, hbd, fun ζ hζ hζc u hu => ?_⟩
  clear hf₂ hg₂ hf₃ hg₃ hf₄ hg₄ hr₁ hr₂ hRW
  have hAxP : B.toPlaces.HasBoundedNormMultiplicity := hAx.pl
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν, M < ν → ζ ν = 0 := by
    obtain ⟨M, hM⟩ := hζc.isCompact.bddAbove
    refine ⟨max M 0, le_max_right _ _, fun ν hν => ?_⟩
    by_contra hne
    have h1 : ν ≤ M := hM (subset_tsupport _ hne)
    linarith [le_max_left M 0]
  have hT2' : (2 : ℝ) ≤ W.T i := hAx.T1 i
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith)
  have hcy : (0 : ℝ) ≤ c.y := by
    unfold Consts.y Consts.ϑ; positivity
  set L : ℝ := Real.exp M * W.X i ^ (A₁ B) with hLdef
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hM0) (one_le_pow₀ hX1)
  have hF0 := hFW i hT2 vdm ψ η j (adm_mono hr2 hAdm) ζ M 0 u hζ hζc hM hu le_rfl hcy
  have hG := weightIntegralAt_zero W i vdm ψ η j e₄ ζ u
  have hΘ := th0 W i ψ u
  rw [hG, hΘ] at hF0
  set s : ℝ := max s₀ L with hsdef
  obtain ⟨Nn, hNc, cf, ν, a, m, hsum, hid, hgr⟩ := hs s (le_max_left _ _) u hu
  have hζs : ∀ ν, Real.log s - A₁ B * A9.lX W i < ν → ζ ν = 0 := by
    intro ν hν
    apply hM
    have hLpos : 0 < L := by positivity
    have hlog : Real.log L ≤ Real.log s := Real.log_le_log hLpos (le_max_right _ _)
    have hlL : Real.log L = M + A₁ B * A9.lX W i := by
      rw [hLdef, Real.log_mul (Real.exp_pos M).ne' (by positivity), Real.log_exp, Real.log_pow, A9.lX]
    linarith
  rw [← hgr ζ hζ hζc hζs]
  have hlogT : 2 ≤ Real.log (W.T i) := by
    have := Real.log_le_log (Real.exp_pos 2) hTe
    rwa [Real.log_exp] at this
  have hι : 0 < W.ι i := by
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; exact one_div_pos.mpr (by linarith)
  have hι2 : 2 * W.ι i ≤ 1 := by
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
    rw [mul_one_div, div_le_one (by linarith)]; exact hlogT
  have := hNc
  have hSel' := hSel (hh B p.natDegree) (max (max r₁ r₂) 2) (hh B p.natDegree) ζ η (W.ι i - u.re) (W.ι i)
    (fun _ => 2 * W.ι i) Nn cf ν a m hr3 hζ hζc (fun k => (hAdm.2.2.2 k).2.2)
    (fun _ => ⟨by linarith, hι2⟩) hι hsum
  have hpi : ((2 * Real.pi : ℂ) ^ (hh B p.natDegree + 2)) ≠ 0 := by
    apply pow_ne_zero; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  calc A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z + ζ 0 * ss W.S vdm _ ψ η j
      = coefficientwiseIntegralV W c i e₂ volume (A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) (fun t => A9.Θφ W i u t + A9.Θψ W i ψ u t) z := by
        simp only [A9.CenteredKernelCutoff, Pi.sub_apply, sub_add_cancel]
    _ = ∑ᶠ μ : B.P →₀ ℕ, (∫ t, A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * mono (A9.Θφ W i u t + A9.Θψ W i ψ u t) μ) *
          MvPowerSeries.coeff μ (QuadraticExpSeries (WeightExpansionGrouping.ell W c i e₂ z)) := integral_apply_eq_finsum_coeff hT.1 c W hAxP i e₂ volume _ _ L hF0 z
    _ = ∫ t, A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * WeightExpansionGrouping.TruncatedThetaExponential W c i ψ e₂ s z u t :=
        hTr B.toPlaces hAxP (A9.LineParameters (hh B p.natDegree)) volume _ _ L s _ hL1 (le_max_right _ _) hF0
    _ = ((2 * Real.pi : ℂ) ^ (hh B p.natDegree + 2))⁻¹ * ((2 * Real.pi : ℂ) ^ (hh B p.natDegree + 2) *
          ∑' n, cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ)) := by
        rw [← hSel', ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [weight_eq_prod_mul_weightTimesExponential, hid t]
        rfl
    _ = _ := by rw [inv_mul_cancel_left₀ hpi]
end ArtinGaloisProofs.WeightFactorizationAssembly
