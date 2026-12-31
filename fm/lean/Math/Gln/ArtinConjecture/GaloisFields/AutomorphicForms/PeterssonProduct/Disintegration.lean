import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Set Filter
open scoped Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.PeriodSlabDisintegration
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G]

structure Split (G : Type) [Group G] [TopologicalSpace G] where
  H : Subgroup G
  L : G → ℝ
  z : ℝ → G
  hL : Continuous L
  hz : Continuous z
  L_mul : ∀ x y, L (x * y) = L x + L y
  L_z : ∀ s, L (z s) = s
  z_add : ∀ s t, z (s + t) = z s * z t
  z_comm : ∀ s x, z s * x = x * z s
  z_mem : ∀ s, z s ∈ H

variable (X : Split G)

def Split.p (x : G) : G := x * X.z (-X.L x)
def Split.m (q : ℝ × G) : G := q.2 * X.z q.1
def Split.S : Set G := X.L ⁻¹' Icc 0 1
def Split.ν (μ : Measure G) : Measure G := (μ.restrict X.S).map X.p

theorem Split.p_cont : Continuous X.p := continuous_id.mul (X.hz.comp X.hL.neg)
theorem Split.m_cont : Continuous X.m := continuous_snd.mul (X.hz.comp continuous_fst)
theorem Split.S_meas : MeasurableSet X.S := X.hL.measurable measurableSet_Icc
theorem Split.L_p (x : G) : X.L (X.p x) = 0 := by rw [Split.p, X.L_mul, X.L_z, add_neg_cancel]
theorem Split.z_zero : X.z 0 = 1 := by
  have h := X.z_add 0 0
  rw [add_zero] at h
  exact left_eq_mul.1 h
theorem Split.p_z (x : G) (s : ℝ) : X.p x * X.z s = x * X.z (s - X.L x) := by
  rw [Split.p, mul_assoc, ← X.z_add, neg_add_eq_sub]
theorem Split.p_left (h x : G) (h0 : X.L h = 0) : X.p (h * x) = h * X.p x := by
  rw [Split.p, Split.p, X.L_mul, h0, zero_add, mul_assoc]

variable (μ : Measure G)

theorem Split.ν_fin [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasureOnCompacts (X.ν μ) := by
  refine ⟨fun K hK => ?_⟩
  let K' : Set G := (fun q : G × ℝ => q.1 * X.z q.2) '' (closure K ×ˢ Icc 0 1)
  have hK' : IsCompact K' :=
    (hK.closure.prod isCompact_Icc).image (continuous_fst.mul (X.hz.comp continuous_snd))
  have hm : MeasurableSet (closure K) := isClosed_closure.measurableSet
  calc X.ν μ K ≤ X.ν μ (closure K) := measure_mono subset_closure
    _ = μ (X.p ⁻¹' closure K ∩ X.S) := by
        rw [Split.ν, Measure.map_apply X.p_cont.measurable hm, Measure.restrict_apply (X.p_cont.measurable hm)]
    _ ≤ μ K' := by
        refine measure_mono ?_
        rintro x ⟨hx, hS⟩
        refine ⟨(X.p x, X.L x), ⟨hx, hS⟩, ?_⟩
        show X.p x * X.z (X.L x) = x
        rw [X.p_z, sub_self, X.z_zero, mul_one]
    _ < ⊤ := hK'.measure_lt_top

theorem Split.ν_supp (hH : MeasurableSet (X.H : Set G)) (h0 : μ (X.H : Set G)ᶜ = 0) :
    X.ν μ ({x | x ∈ X.H ∧ X.L x = 0})ᶜ = 0 := by
  have hA : MeasurableSet ({x | x ∈ X.H ∧ X.L x = 0})ᶜ :=
    (hH.inter (X.hL.measurable (measurableSet_singleton (0 : ℝ)))).compl
  rw [Split.ν, Measure.map_apply X.p_cont.measurable hA]
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le))
  intro x hx hxH
  exact hx ⟨X.H.mul_mem hxH (X.z_mem _), X.L_p x⟩

theorem Split.ν_left (hl : ∀ h ∈ X.H, μ.map (fun x => h * x) = μ) (h : G) (hh : h ∈ X.H) (h0 : X.L h = 0) :
    (X.ν μ).map (h * ·) = X.ν μ := by
  have hm : Measurable fun x : G => h * x := (continuous_const.mul continuous_id).measurable
  have hS : (fun x : G => h * x) ⁻¹' X.S = X.S := by
    ext x
    simp [Split.S, X.L_mul, h0]
  have hr : (μ.restrict X.S).map (fun x => h * x) = μ.restrict X.S := by
    conv_rhs => rw [← hl h hh, Measure.restrict_map hm X.S_meas, hS]
  have hf : ((h * ·) ∘ X.p) = X.p ∘ fun x => h * x := funext fun x => (X.p_left h x h0).symm
  rw [Split.ν, Measure.map_map hm X.p_cont.measurable, hf, ← Measure.map_map X.p_cont.measurable hm, hr]

theorem Split.eq_map_prod_of_right_invariant [SFinite μ] (hr : ∀ h ∈ X.H, μ.map (fun x => x * h) = μ) :
    μ = ((volume : Measure ℝ).prod (X.ν μ)).map X.m := by
  haveI : SFinite (X.ν μ) := by unfold Split.ν; infer_instance
  refine Measure.ext fun A hA => ?_
  let F : G → ℝ≥0∞ := A.indicator 1
  have hF : Measurable F := measurable_one.indicator hA
  let I : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1
  have hI : Measurable I := measurable_one.indicator measurableSet_Icc
  have hL : Measurable X.L := X.hL.measurable
  have hFm : Measurable fun q : G × ℝ => F (q.1 * X.z q.2) :=
    hF.comp (continuous_fst.mul (X.hz.comp continuous_snd)).measurable
  have hIF : Measurable fun q : G × ℝ => I (X.L q.1 - q.2) * F q.1 :=
    (hI.comp ((hL.comp measurable_fst).sub measurable_snd)).mul (hF.comp measurable_fst)
  have hIF' : Measurable fun q : G × ℝ => I (X.L q.1) * F (q.1 * X.z q.2) :=
    (hI.comp (hL.comp measurable_fst)).mul hFm
  have h1 : ∀ x, ∫⁻ s : ℝ, I (X.L x - s) * F x = F x := fun x => by
    have e : (fun s : ℝ => I (X.L x - s)) = (Icc (X.L x - 1) (X.L x)).indicator 1 := by
      funext s
      simp only [I, Set.indicator_apply, mem_Icc, Pi.one_apply]
      refine if_congr ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩ rfl rfl
    rw [lintegral_mul_const _ (f := fun s => I (X.L x - s)) (hI.comp (measurable_const.sub measurable_id)), e,
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    simp
  have h2 : ∀ s : ℝ, ∫⁻ x, I (X.L x - s) * F x ∂μ = ∫⁻ x, I (X.L x) * F (x * X.z s) ∂μ := fun s => by
    conv_lhs => rw [← hr _ (X.z_mem s)]
    rw [lintegral_map (f := fun x => I (X.L x - s) * F x) ((hI.comp (hL.sub_const s)).mul hF)
      (g := fun x => x * X.z s) (continuous_id.mul continuous_const).measurable]
    simp [X.L_mul, X.L_z]
  calc μ A = ∫⁻ x, F x ∂μ := (lintegral_indicator_one hA).symm
    _ = ∫⁻ x, (∫⁻ s : ℝ, I (X.L x - s) * F x) ∂μ := lintegral_congr fun x => (h1 x).symm
    _ = ∫⁻ s : ℝ, ∫⁻ x, I (X.L x - s) * F x ∂μ := lintegral_lintegral_swap hIF.aemeasurable
    _ = ∫⁻ s : ℝ, ∫⁻ x, I (X.L x) * F (x * X.z s) ∂μ := lintegral_congr h2
    _ = ∫⁻ x, (∫⁻ s : ℝ, I (X.L x) * F (x * X.z s)) ∂μ := (lintegral_lintegral_swap hIF'.aemeasurable).symm
    _ = ∫⁻ x, X.S.indicator (fun x => ∫⁻ s : ℝ, F (X.p x * X.z s)) x ∂μ := lintegral_congr fun x => by
        by_cases hx : x ∈ X.S
        · have hI1 : I (X.L x) = 1 := Set.indicator_of_mem (show X.L x ∈ Icc (0:ℝ) 1 from hx) _
          rw [Set.indicator_of_mem hx]
          simp only [hI1, one_mul, X.p_z]
          exact (lintegral_sub_right_eq_self (fun s => F (x * X.z s)) (X.L x)).symm
        · have hI0 : I (X.L x) = 0 := Set.indicator_of_notMem (show X.L x ∉ Icc (0:ℝ) 1 from hx) _
          rw [Set.indicator_of_notMem hx]
          simp [hI0]
    _ = ∫⁻ x in X.S, (∫⁻ s : ℝ, F (X.p x * X.z s)) ∂μ := lintegral_indicator X.S_meas _
    _ = ∫⁻ u, (∫⁻ s : ℝ, F (u * X.z s)) ∂(X.ν μ) :=
        (lintegral_map hFm.lintegral_prod_right' X.p_cont.measurable).symm
    _ = ∫⁻ q, F (X.m q) ∂((volume : Measure ℝ).prod (X.ν μ)) :=
        (lintegral_prod_symm _ (hF.comp X.m_cont.measurable).aemeasurable).symm
    _ = ∫⁻ x, F x ∂((volume : Measure ℝ).prod (X.ν μ)).map X.m := (lintegral_map hF X.m_cont.measurable).symm
    _ = _ := lintegral_indicator_one hA

theorem setIntegral_slab_eq_zero [IsFiniteMeasureOnCompacts μ] (hH : MeasurableSet (X.H : Set G)) (h0 : μ (X.H : Set G)ᶜ = 0)
    (hlr : ∀ h ∈ X.H, μ.map (fun x => h * x) = μ ∧ μ.map (fun x => x * h) = μ)
    (Γ : Subgroup G) [Countable Γ] (hΓ : ∀ γ ∈ Γ, γ ∈ X.H ∧ X.L γ = 0) (D : Set G)
    (hD : IsFundamentalDomain Γ D μ) (J : Set ℝ) (hJ : MeasurableSet J) (f : G → ℂ)
    (hper : ∀ (s : ℝ) (ν : Measure G) (E : Set G), IsFiniteMeasureOnCompacts ν →
      ν ({x | x ∈ X.H ∧ X.L x = 0})ᶜ = 0 → (∀ h, h ∈ X.H → X.L h = 0 → ν.map (h * ·) = ν) →
      IsFundamentalDomain Γ E ν → ∫ u in E, f (u * X.z s) ∂ν = 0) :
    ∫ x in D ∩ X.L ⁻¹' J, f x ∂μ = 0 := by
  let ν := X.ν μ
  haveI : IsFiniteMeasureOnCompacts ν := X.ν_fin μ
  let D0 := toMeasurable μ D
  have hD0 : MeasurableSet D0 := measurableSet_toMeasurable μ D
  have hDe : D0 =ᵐ[μ] D := hD.nullMeasurableSet.toMeasurable_ae_eq
  have hq : ∀ γ : Γ, Measure.QuasiMeasurePreserving (fun x => γ.1 * x) μ μ := fun γ =>
    MeasurePreserving.quasiMeasurePreserving
      ⟨(continuous_const.mul continuous_id).measurable, (hlr _ (hΓ _ γ.2).1).1⟩
  have hsm : ∀ (γ : Γ) (s : Set G), γ • s = (fun x => (γ⁻¹ : Γ).1 * x) ⁻¹' s := fun γ s => by
    ext x; exact Set.mem_smul_set_iff_inv_smul_mem
  have hdis : ∀ γ δ : Γ, γ ≠ δ →
      ∀ᵐ x ∂μ, ¬ ((γ⁻¹ : Γ).1 * x ∈ D0 ∧ (δ⁻¹ : Γ).1 * x ∈ D0) := fun γ δ hne => by
    have h := hD.aedisjoint hne
    simp only [Function.onFun, hsm] at h
    have h2 := h.congr ((hq γ⁻¹).preimage_ae_eq hDe) ((hq δ⁻¹).preimage_ae_eq hDe)
    rw [ae_iff]
    simpa [AEDisjoint, Set.inter_def] using h2
  have hcov : ∀ᵐ x ∂μ, ∃ γ : Γ, γ.1 * x ∈ D0 := by
    filter_upwards [hD.ae_covers] with x ⟨γ, hγ⟩
    exact ⟨γ, subset_toMeasurable μ D hγ⟩
  have hmap : μ = ((volume : Measure ℝ).prod ν).map X.m := X.eq_map_prod_of_right_invariant μ fun h hh => (hlr h hh).2
  have hpush : ∀ Q : G → Prop, (∀ᵐ x ∂μ, Q x) → ∀ᵐ s : ℝ, ∀ᵐ u ∂ν, Q (u * X.z s) := fun Q hQ => by
    rw [hmap] at hQ
    exact Measure.ae_ae_of_ae_prod (p := fun q => Q (X.m q)) (ae_of_ae_map X.m_cont.measurable.aemeasurable hQ)
  have hcovs := hpush _ hcov
  have hdiss : ∀ᵐ s : ℝ, ∀ γ δ : Γ, γ ≠ δ →
      ∀ᵐ u ∂ν, ¬ ((γ⁻¹ : Γ).1 * (u * X.z s) ∈ D0 ∧ (δ⁻¹ : Γ).1 * (u * X.z s) ∈ D0) := by
    rw [ae_all_iff]
    intro γ
    rw [ae_all_iff]
    intro δ
    by_cases hne : γ = δ
    · exact ae_of_all _ fun s h => absurd hne h
    · filter_upwards [hpush _ (hdis γ δ hne)] with s hs _ using hs
  have hsupp : ν ({x | x ∈ X.H ∧ X.L x = 0})ᶜ = 0 := X.ν_supp μ hH h0
  have hzero : ∀ᵐ u ∂ν, X.L u = 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun u hu (hh : u ∈ X.H ∧ X.L u = 0) => hu hh.2) hsupp
  have hinner : ∀ᵐ s : ℝ, ∫ u, (D0 ∩ X.L ⁻¹' J).indicator f (u * X.z s) ∂ν = 0 := by
    filter_upwards [hcovs, hdiss] with s hc hd
    let E : Set G := {u | u * X.z s ∈ D0}
    have hE : MeasurableSet E := (continuous_id.mul continuous_const).measurable hD0
    have hFD : IsFundamentalDomain Γ E ν := by
      refine ⟨hE.nullMeasurableSet, ?_, ?_⟩
      · filter_upwards [hc] with u ⟨γ, hγ⟩
        refine ⟨γ, ?_⟩
        show γ.1 * u * X.z s ∈ D0
        rwa [mul_assoc]
      · intro γ δ hne
        have h := hd γ δ hne
        rw [ae_iff] at h
        refine measure_mono_null ?_ h
        intro u hu
        simp only [hsm] at hu
        simpa [E, mul_assoc] using hu
    have hz := hper s ν E inferInstance hsupp (fun h hh hL0 => X.ν_left μ (fun h hh => (hlr h hh).1) h hh hL0) hFD
    by_cases hs : s ∈ J
    · rw [← hz, ← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hzero] with u hu
      by_cases hm : u * X.z s ∈ D0
      · rw [Set.indicator_of_mem (show u ∈ E from hm), Set.indicator_of_mem]
        exact ⟨hm, by rw [Set.mem_preimage, X.L_mul, X.L_z, hu, zero_add]; exact hs⟩
      · rw [Set.indicator_of_notMem (show u ∉ E from hm), Set.indicator_of_notMem fun h => hm h.1]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero] with u hu
      simp [X.L_mul, X.L_z, hu, hs]
  have hU : MeasurableSet (D0 ∩ X.L ⁻¹' J) := hD0.inter (X.hL.measurable hJ)
  have hDD : (D ∩ X.L ⁻¹' J : Set G) =ᵐ[μ] (D0 ∩ X.L ⁻¹' J : Set G) := hDe.symm.inter (ae_eq_refl _)
  rw [setIntegral_congr_set hDD, ← integral_indicator hU]
  by_cases hi : Integrable ((D0 ∩ X.L ⁻¹' J).indicator f) μ
  · rw [hmap] at hi ⊢
    rw [integral_map X.m_cont.measurable.aemeasurable hi.aestronglyMeasurable,
      integral_prod (fun q => (D0 ∩ X.L ⁻¹' J).indicator f (X.m q)) ((integrable_map_measure hi.aestronglyMeasurable X.m_cont.measurable.aemeasurable).1 hi)]
    exact integral_eq_zero_of_ae hinner
  · exact integral_undef hi

end ArtinGaloisProofs.PeriodSlabDisintegration
