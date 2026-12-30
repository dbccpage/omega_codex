import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.Charts

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem Param.mono (h : S.Param ψ U) {V : Set ℂ} (hV : IsOpen V) (hs : V ⊆ U) : S.Param ψ V where
  isOpen := hV
  inj := h.inj.mono hs
  cont := h.cont.mono hs
  an z hz := h.an z (hs hz)

theorem contDiffAt_congr_of_eventuallyEq {f g : ℂ → ℂ} {x : ℂ} {m : WithTop ℕ∞} (h : f =ᶠ[𝓝 x] g) :
    ContDiffAt ℝ m f x ↔ ContDiffAt ℝ m g x :=
  ⟨fun H => H.congr_of_eventuallyEq h.symm, fun H => H.congr_of_eventuallyEq h⟩

theorem basic_ev_src (h : S.Param ψ U) (hz : z ∈ U) (Q : S.C) (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    ∀ᶠ u in 𝓝 z, u ∈ U ∧ ψ u ∈ (chartAt ℂ Q).source := by
  have hc : ContinuousAt ψ z := h.cont.continuousAt (h.isOpen.mem_nhds hz)
  filter_upwards [h.isOpen.mem_nhds hz, hc.preimage_mem_nhds ((chartAt ℂ Q).open_source.mem_nhds hQ)]
    with u h1 h2 using ⟨h1, h2⟩

theorem Param.analyticAt_chart_comp_param (h : S.Param ψ U) (hz : z ∈ U) (hP : ψ z ∈ (chartAt ℂ P).source) :
    AnalyticAt ℂ (chartAt ℂ P ∘ ψ) z := by
  have h1 : AnalyticAt ℂ (chartAt ℂ P ∘ S.loc (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) :=
    analyticAt_chart_transition (ψ z) P (pt_mem _) (by show S.loc (ψ z) (S.pt (ψ z)) ∈ _; rw [loc_pt]; exact hP)
  have h2 := h1.comp (h.an z hz)
  refine h2.congr ?_
  filter_upwards [basic_ev_src h hz (ψ z) (mem_chart_source ℂ _)] with u hu
  simp [loc, (chartAt ℂ (ψ z)).left_inv hu.2]

theorem basic_deriv_ne (h : S.Param ψ U) (hz : z ∈ U) (Q : S.C) (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    deriv (chartAt ℂ Q ∘ ψ) z ≠ 0 := by
  refine deriv_ne_zero_of_injOn (h.analyticAt_chart_comp_param hz hQ) (U := U ∩ ψ ⁻¹' (chartAt ℂ Q).source)
    (basic_ev_src h hz Q hQ) ?_
  intro u hu v hv e
  exact h.inj hu.1 hv.1 ((chartAt ℂ Q).injOn hu.2 hv.2 e)

theorem Param.jac_ne (h : S.Param ψ U) (hz : z ∈ U) : S.jac ψ z ≠ 0 :=
  basic_deriv_ne h hz (ψ z) (mem_chart_source ℂ _)

theorem basic_jac_eq (h : S.Param ψ U) (hz : z ∈ U) (Q : S.C) (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    S.jac ψ z = S.jac (S.loc Q) (chartAt ℂ Q (ψ z)) * deriv (chartAt ℂ Q ∘ ψ) z := by
  have hw : chartAt ℂ Q (ψ z) ∈ (chartAt ℂ Q).target := (chartAt ℂ Q).map_source hQ
  have hl : S.loc Q (chartAt ℂ Q (ψ z)) = ψ z := (chartAt ℂ Q).left_inv hQ
  have h1 : AnalyticAt ℂ (chartAt ℂ (ψ z) ∘ S.loc Q) (chartAt ℂ Q (ψ z)) :=
    analyticAt_chart_transition Q (ψ z) hw (by rw [hl]; exact mem_chart_source ℂ _)
  have h2 : AnalyticAt ℂ (chartAt ℂ Q ∘ ψ) z := h.analyticAt_chart_comp_param hz hQ
  have e : chartAt ℂ (ψ z) ∘ ψ =ᶠ[𝓝 z] (chartAt ℂ (ψ z) ∘ S.loc Q) ∘ (chartAt ℂ Q ∘ ψ) := by
    filter_upwards [basic_ev_src h hz Q hQ] with u hu
    simp [loc, (chartAt ℂ Q).left_inv hu.2]
  have e2 := deriv_comp z h1.differentiableAt h2.differentiableAt
  unfold jac
  rw [hl, e.deriv_eq]
  exact e2

theorem basic_pull_eq (h : S.Param ψ U) (hz : z ∈ U) (Q : S.C) (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    S.pull p q a ψ z = S.rd p q a Q ((chartAt ℂ Q ∘ ψ) z) * (deriv (chartAt ℂ Q ∘ ψ) z ^ p *
      conj (deriv (chartAt ℂ Q ∘ ψ) z ^ q)) := by
  have hl : S.loc Q (chartAt ℂ Q (ψ z)) = ψ z := (chartAt ℂ Q).left_inv hQ
  simp only [pull, rd, Function.comp_apply, hl]
  rw [basic_jac_eq h hz Q hQ, mul_zpow, map_mul, mul_zpow, map_zpow₀]
  ring

theorem basic_pull_ev (h : S.Param ψ U) (hz : z ∈ U) (Q : S.C) (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    S.pull p q a ψ =ᶠ[𝓝 z] fun u => S.rd p q a Q ((chartAt ℂ Q ∘ ψ) u) * (deriv (chartAt ℂ Q ∘ ψ) u ^ p *
      conj (deriv (chartAt ℂ Q ∘ ψ) u ^ q)) := by
  filter_upwards [basic_ev_src h hz Q hQ] with u hu
  exact basic_pull_eq h hu.1 Q hu.2

theorem analyticAt_deriv_zpow_mul_conj_zpow_zero {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (p : ℤ) :
    AnalyticAt ℂ (fun u => deriv τ u ^ p * conj (deriv τ u ^ (0 : ℤ))) z := by
  simp only [zpow_zero, map_one, mul_one]
  exact hτ.deriv.zpow h0

theorem contDiffAt_deriv_zpow_mul_conj_zpow {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (p q : ℤ) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun u => deriv τ u ^ p * conj (deriv τ u ^ q)) z := by
  have hA : AnalyticAt ℂ (fun u => deriv τ u ^ p) z := hτ.deriv.zpow h0
  have hB : AnalyticAt ℂ (fun u => deriv τ u ^ q) z := hτ.deriv.zpow h0
  have hc : ContDiff ℝ m (fun w : ℂ => conj w) := Complex.conjCLE.contDiff
  exact ((hA.contDiffAt.restrict_scalars ℝ).of_le le_top).mul
    (hc.contDiffAt.comp z ((hB.contDiffAt.restrict_scalars ℝ).of_le le_top))

theorem basic_g_ne {τ : ℂ → ℂ} (h0 : deriv τ z ≠ 0) (p q : ℤ) :
    deriv τ z ^ p * conj (deriv τ z ^ q) ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ h0) ((map_ne_zero _).2 (zpow_ne_zero _ h0))

theorem Param.holAt_iff (h : S.Param ψ U) (hz : z ∈ U) : S.HolAt p a (ψ z) ↔ AnalyticAt ℂ (S.pull p 0 a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  rw [analyticAt_congr (basic_pull_ev h hz _ hQ (p := p) (q := 0) (a := a)),
    analyticAt_comp_mul_iff hτ h0 (analyticAt_deriv_zpow_mul_conj_zpow_zero hτ h0 p) (basic_g_ne h0 p 0)]
  rfl

theorem Param.merAt_iff (h : S.Param ψ U) (hz : z ∈ U) : S.IsMeromorphicTensorAt p a (ψ z) ↔ MeromorphicAt (S.pull p 0 a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  have ev := (basic_pull_ev h hz _ hQ (p := p) (q := 0) (a := a)).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
  have key := meromorphicAt_comp_mul_iff (f := S.rd p 0 a (ψ z)) hτ h0 (analyticAt_deriv_zpow_mul_conj_zpow_zero hτ h0 p) (basic_g_ne h0 p 0)
  exact ⟨fun H => (key.2 H).congr ev.symm, fun H => key.1 (H.congr ev)⟩

theorem Param.ord_eq (h : S.Param ψ U) (hz : z ∈ U) : S.ord p a (ψ z) = meromorphicOrderAt (S.pull p 0 a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  have ev := (basic_pull_ev h hz _ hQ (p := p) (q := 0) (a := a)).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
  rw [meromorphicOrderAt_congr ev, basic_ord_comp hτ h0 (analyticAt_deriv_zpow_mul_conj_zpow_zero hτ h0 p) (basic_g_ne h0 p 0)]
  rfl

theorem Param.surfaceContDiffAt_iff_contDiffAt_pull (h : S.Param ψ U) (hz : z ∈ U) : S.SurfaceContDiffAt n p q a (ψ z) ↔ ContDiffAt ℝ n (S.pull p q a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  rw [contDiffAt_congr_of_eventuallyEq (basic_pull_ev h hz _ hQ (p := p) (q := q) (a := a)),
    contDiffAt_comp_mul_iff hτ h0 (contDiffAt_deriv_zpow_mul_conj_zpow hτ h0 p q) (basic_g_ne h0 p q)]
  rfl

theorem Param.smoothAt_iff (h : S.Param ψ U) (hz : z ∈ U) :
    S.SmoothAt p q a (ψ z) ↔ ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ (S.pull p q a ψ) u := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  unfold SmoothAt
  have hm : 𝓝 (S.pt (ψ z)) = map (chartAt ℂ (ψ z) ∘ ψ) (𝓝 z) := (basic_map_nhds hτ h0).symm
  rw [hm, eventually_map]
  refine eventually_congr ?_
  filter_upwards [basic_ev_src h hz _ hQ] with u hu
  have hτu := h.analyticAt_chart_comp_param hu.1 hu.2
  have h0u := basic_deriv_ne h hu.1 _ hu.2
  rw [contDiffAt_congr_of_eventuallyEq (basic_pull_ev h hu.1 _ hu.2 (p := p) (q := q) (a := a)),
    contDiffAt_comp_mul_iff hτu h0u (contDiffAt_deriv_zpow_mul_conj_zpow hτu h0u p q) (basic_g_ne h0u p q)]

theorem Param.jac_comp (h : S.Param ψ U) {τ : ℂ → ℂ} (ha : DifferentiableAt ℂ τ z) (hz : τ z ∈ U) :
    S.jac (ψ ∘ τ) z = S.jac ψ (τ z) * deriv τ z := by
  unfold jac
  exact deriv_comp z (h.an (τ z) hz).differentiableAt ha

theorem Param.pull_comp (h : S.Param ψ U) {τ : ℂ → ℂ} (ha : DifferentiableAt ℂ τ z) (hz : τ z ∈ U) :
    S.pull p q a (ψ ∘ τ) z = S.pull p q a ψ (τ z) * deriv τ z ^ p * conj (deriv τ z) ^ q := by
  simp only [pull, h.jac_comp ha hz, mul_zpow, map_mul, Function.comp_apply]
  ring

theorem pull_congr {φ : ℂ → S.C} (h : ψ =ᶠ[𝓝 z] φ) : S.pull p q a ψ =ᶠ[𝓝 z] S.pull p q a φ := by
  filter_upwards [h.eventually_nhds] with u hu
  have e : ψ u = φ u := Filter.Eventually.self_of_nhds (p := fun x => ψ x = φ x) hu
  have hj : S.jac ψ u = S.jac φ u := by
    unfold jac; rw [e]; exact (Filter.EventuallyEq.fun_comp hu (chartAt ℂ (φ u))).deriv_eq
  simp only [pull, e, hj]

theorem Param.comp (h : S.Param ψ U) {τ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (ha : AnalyticOnNhd ℂ τ V)
    (hi : InjOn τ V) (hm : MapsTo τ V U) : S.Param (ψ ∘ τ) V where
  isOpen := hV
  inj := h.inj.comp hi hm
  cont := h.cont.comp ha.continuousOn hm
  an z hz := (h.an (τ z) (hm hz)).comp (ha z hz)

theorem basic_param_inv (h : S.Param ψ U) (hz : z ∈ U) : ∃ g : S.C → ℂ, ContinuousAt g (ψ z) ∧ g (ψ z) = z ∧
    (∀ᶠ u in 𝓝 z, g (ψ u) = u) ∧ (∀ᶠ w in 𝓝 (ψ z), ψ (g w) = w) ∧ AnalyticAt ℂ (g ∘ S.loc (ψ z)) (S.pt (ψ z)) := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  obtain ⟨σ, hσ, hσz, hl, hr⟩ := basic_exists_inv hτ h0
  have hcc : ContinuousAt (chartAt ℂ (ψ z)) (ψ z) := (chartAt ℂ (ψ z)).continuousAt hQ
  refine ⟨σ ∘ chartAt ℂ (ψ z), ContinuousAt.comp_of_eq hσ.continuousAt hcc rfl, hσz, ?_, ?_, ?_⟩
  · exact hl
  · have hs : Tendsto (σ ∘ chartAt ℂ (ψ z)) (𝓝 (ψ z)) (𝓝 z) := by
      have := (ContinuousAt.comp_of_eq hσ.continuousAt hcc rfl).tendsto
      have e : (σ ∘ chartAt ℂ (ψ z)) (ψ z) = z := hσz
      rwa [e] at this
    filter_upwards [(chartAt ℂ (ψ z)).open_source.mem_nhds hQ, hcc.tendsto.eventually hr,
      hs.eventually (basic_ev_src h hz _ hQ)] with w h1 h2 h3
    exact (chartAt ℂ (ψ z)).injOn h3.2 h1 h2
  · refine hσ.congr ?_
    filter_upwards [(chartAt ℂ (ψ z)).open_target.mem_nhds (pt_mem (ψ z))] with w hw
    simp [loc, (chartAt ℂ (ψ z)).right_inv hw]

end Surf
end AbcNumberFields.Torelli
