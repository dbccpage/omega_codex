import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.Parametrizations

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

theorem basic_diff_comp_iff {τ f g : ℂ → ℂ} {z : ℂ} (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0)
    (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    DifferentiableAt ℝ (fun u => f (τ u) * g u) z ↔ DifferentiableAt ℝ f (τ z) := by
  have hτr : ∀ {w : ℂ} {k : ℂ → ℂ}, AnalyticAt ℂ k w → DifferentiableAt ℝ k w := fun {w k} hk =>
    hk.differentiableAt.restrictScalars ℝ
  constructor
  · intro h
    obtain ⟨σ, hσ, hσz, hl, hr⟩ := basic_exists_inv hτ h0
    have h1 : DifferentiableAt ℝ (fun u => (f (τ u) * g u) * (g u)⁻¹) z := h.mul (hg.inv hg0)
    have h2 : DifferentiableAt ℝ (fun w => (f (τ (σ w)) * g (σ w)) * (g (σ w))⁻¹) (τ z) := by
      have h1' : DifferentiableAt ℝ (fun u => (f (τ u) * g u) * (g u)⁻¹) (σ (τ z)) := by rw [hσz]; exact h1
      exact h1'.comp (τ z) (hτr hσ)
    refine h2.congr_of_eventuallyEq ?_
    have hgs : ∀ᶠ w in 𝓝 (τ z), g (σ w) ≠ 0 := by
      have hc : ContinuousAt (fun w => g (σ w)) (τ z) :=
        ContinuousAt.comp (by rw [hσz]; exact hg.continuousAt) hσ.continuousAt
      exact hc.eventually_ne (by rw [hσz]; exact hg0)
    filter_upwards [hr, hgs] with w hw hw'
    simp [hw, hw']
  · intro h
    exact (h.comp z (hτr hτ)).mul hg

theorem basic_map_of_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) (hgf : ∀ᶠ u in 𝓝 x, g (f u) = u)
    (hfg : ∀ᶠ w in 𝓝 (f x), f (g w) = w) : map f (𝓝 x) = 𝓝 (f x) ∧ map f (𝓝[≠] x) = 𝓝[≠] (f x) := by
  have hx : g (f x) = x := hgf.self_of_nhds
  have hg' : Tendsto g (𝓝 (f x)) (𝓝 x) := by have := hg.tendsto; rwa [hx] at this
  constructor
  · apply le_antisymm hf
    calc 𝓝 (f x) = map (f ∘ g) (𝓝 (f x)) := by
          conv_lhs => rw [← Filter.map_id (f := 𝓝 (f x))]
          exact Filter.map_congr (hfg.mono fun w hw => hw.symm)
      _ = map f (map g (𝓝 (f x))) := (Filter.map_map).symm
      _ ≤ map f (𝓝 x) := map_mono hg'
  · apply le_antisymm (Surf.basic_tendsto_ne hgf (fun u hu v hv e => by rw [← hu, ← hv, e]) hf)
    have h2 : Tendsto g (𝓝[≠] (f x)) (𝓝[≠] x) := by
      have := Surf.basic_tendsto_ne hfg (fun u hu v hv e => by rw [← hu, ← hv, e]) hg
      rwa [hx] at this
    calc 𝓝[≠] (f x) = map (f ∘ g) (𝓝[≠] (f x)) := by
          conv_lhs => rw [← Filter.map_id (f := 𝓝[≠] (f x))]
          exact Filter.map_congr ((hfg.filter_mono nhdsWithin_le_nhds).mono fun w hw => hw.symm)
      _ = map f (map g (𝓝[≠] (f x))) := (Filter.map_map).symm
      _ ≤ map f (𝓝[≠] x) := map_mono h2

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem Param.map_nhds (h : S.Param ψ U) (hz : z ∈ U) : map ψ (𝓝 z) = 𝓝 (ψ z) := by
  obtain ⟨g, hgc, -, hgf, hfg, -⟩ := basic_param_inv h hz
  exact (basic_map_of_inv (h.cont.continuousAt (h.isOpen.mem_nhds hz)) hgc hgf hfg).1

theorem Param.map_nhdsNE (h : S.Param ψ U) (hz : z ∈ U) : map ψ (𝓝[≠] z) = 𝓝[≠] (ψ z) := by
  obtain ⟨g, hgc, -, hgf, hfg, -⟩ := basic_param_inv h hz
  exact (basic_map_of_inv (h.cont.continuousAt (h.isOpen.mem_nhds hz)) hgc hgf hfg).2

theorem Param.isOpen_image (h : S.Param ψ U) : IsOpen (ψ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← h.map_nhds hz]
  exact image_mem_map (h.isOpen.mem_nhds hz)

theorem Param.trans (h : S.Param ψ U) (hz : z ∈ U) {φ : ℂ → S.C} {V : Set ℂ} {w : ℂ} (h' : S.Param φ V) (hw : w ∈ V)
    (e : φ w = ψ z) : ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ z ∧ τ z = w ∧ deriv τ z ≠ 0 ∧ ψ =ᶠ[𝓝 z] φ ∘ τ := by
  obtain ⟨g, hgc, hgw, hgf, hfg, hgan⟩ := basic_param_inv h' hw
  rw [e] at hgc hfg hgan
  have hgw' : g (ψ z) = w := by rw [← e]; exact hgw
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ : AnalyticAt ℂ (g ∘ ψ) z := by
    refine (AnalyticAt.comp_of_eq hgan (h.an z hz) rfl).congr ?_
    filter_upwards [basic_ev_src h hz _ hQ] with u hu
    simp [loc, (chartAt ℂ (ψ z)).left_inv hu.2]
  have hψc : Tendsto ψ (𝓝 z) (𝓝 (ψ z)) := (h.cont.continuousAt (h.isOpen.mem_nhds hz)).tendsto
  have hev : ψ =ᶠ[𝓝 z] φ ∘ (g ∘ ψ) := by
    filter_upwards [hψc.eventually hfg] with u hu
    exact hu.symm
  refine ⟨g ∘ ψ, hτ, hgw', ?_, hev⟩
  have hφ : AnalyticAt ℂ (chartAt ℂ (ψ z) ∘ φ) ((g ∘ ψ) z) := by
    rw [Function.comp_apply, hgw']
    exact h'.analyticAt_chart_comp_param hw (by rw [e]; exact hQ)
  have e1 : chartAt ℂ (ψ z) ∘ ψ =ᶠ[𝓝 z] (chartAt ℂ (ψ z) ∘ φ) ∘ (g ∘ ψ) := hev.fun_comp _
  have e2 := deriv_comp z hφ.differentiableAt hτ.differentiableAt
  have h0 := basic_deriv_ne h hz _ hQ
  rw [e1.deriv_eq, e2] at h0
  exact right_ne_zero_of_mul h0

theorem chartCoeff_congr (h : a =ᶠ[𝓝 P] b) : S.rd p q a P =ᶠ[𝓝 (S.pt P)] S.rd p q b P := by
  have ht : Tendsto (S.loc P) (𝓝 (S.pt P)) (𝓝 P) := (map_loc_nhds P).le
  filter_upwards [ht.eventually h] with u hu
  simp [rd, pull, hu]

theorem chartCoeff_congr_punctured (h : a =ᶠ[𝓝[≠] P] b) : S.rd p q a P =ᶠ[𝓝[≠] (S.pt P)] S.rd p q b P := by
  have ht : Tendsto (S.loc P) (𝓝[≠] (S.pt P)) (𝓝[≠] P) := (map_loc_nhdsNE P).le
  filter_upwards [ht.eventually h] with u hu
  simp [rd, pull, hu]

theorem basic_holAt_congr (h : S.HolAt p a P) (e : a =ᶠ[𝓝 P] b) : S.HolAt p b P :=
  AnalyticAt.congr h (chartCoeff_congr e)

theorem basic_del_jac (h : S.Param ψ U) (hz : z ∈ U) {x : S.C → ℂ} (hx : S.HolAt 0 x (ψ z)) :
    S.del 0 x (ψ z) * S.jac ψ z = deriv (fun u => x (ψ u)) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have e : (fun u => x (ψ u)) =ᶠ[𝓝 z] S.rd 0 0 x (ψ z) ∘ (chartAt ℂ (ψ z) ∘ ψ) := by
    filter_upwards [basic_ev_src h hz _ hQ] with u hu
    simp [chartCoeff_type_zero_zero, loc, (chartAt ℂ (ψ z)).left_inv hu.2]
  have hx' : AnalyticAt ℂ (S.rd 0 0 x (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) := hx
  rw [e.deriv_eq, deriv_comp z hx'.differentiableAt hτ.differentiableAt]
  unfold del jac
  rw [dz_eq_deriv_of_holomorphic hx.differentiableAt]
  rfl

theorem Param.exists_coord (h : S.Param ψ U) : ∃ x : S.C → ℂ, ∀ z ∈ U,
    x (ψ z) = z ∧ S.HolAt 0 x (ψ z) ∧ S.del 0 x (ψ z) * S.jac ψ z = 1 := by
  classical
  refine ⟨Function.invFunOn ψ U, fun z hz => ?_⟩
  have hx : ∀ u ∈ U, Function.invFunOn ψ U (ψ u) = u := fun u hu => h.inj.leftInvOn_invFunOn hu
  have hhol : S.HolAt 0 (Function.invFunOn ψ U) (ψ z) := by
    obtain ⟨g, hgc, hgz, hgf, hfg, hgan⟩ := basic_param_inv h hz
    have hgU : ∀ᶠ w in 𝓝 (ψ z), g w ∈ U := by
      have := hgc.tendsto; rw [hgz] at this; exact this.eventually (h.isOpen.mem_nhds hz)
    have hg : S.HolAt 0 g (ψ z) := by
      refine AnalyticAt.congr hgan ?_
      filter_upwards [(chartAt ℂ (ψ z)).open_target.mem_nhds (pt_mem (ψ z))] with w hw
      simp [chartCoeff_type_zero_zero]
    refine basic_holAt_congr hg ?_
    filter_upwards [hgU, hfg] with w h1 h2
    rw [← h2, hx _ h1, h2]
  refine ⟨hx z hz, hhol, ?_⟩
  rw [basic_del_jac h hz hhol]
  have e : (fun u => Function.invFunOn ψ U (ψ u)) =ᶠ[𝓝 z] id := by
    filter_upwards [h.isOpen.mem_nhds hz] with u hu using hx u hu
  rw [e.deriv_eq, deriv_id]

theorem basic_holAt_loc {x : S.C → ℂ} {u : ℂ} (hu : u ∈ (chartAt ℂ P).target) :
    S.HolAt p x (S.loc P u) ↔ AnalyticAt ℂ (S.rd p 0 x P) u :=
  (param_loc P).holAt_iff hu

theorem exists_param {x : S.C → ℂ} (hx : S.HolAt 0 x P) (h0 : S.del 0 x P ≠ 0) : ∃ ψ U, S.Param ψ U ∧ x P ∈ U ∧
    ψ (x P) = P ∧ ∀ z ∈ U, x (ψ z) = z ∧ S.del 0 x (ψ z) * S.jac ψ z = 1 := by
  set f := S.rd 0 0 x P with hfdef
  have hf : AnalyticAt ℂ f (S.pt P) := hx
  have hd : deriv f (S.pt P) ≠ 0 := by
    have : S.del 0 x P = deriv f (S.pt P) := dz_eq_deriv_of_holomorphic hf.differentiableAt
    rwa [this] at h0
  have hfc : f (S.pt P) = x P := chartCoeff_center 0 0 x P
  obtain ⟨σ, hσ, hσz, hl, hr⟩ := basic_exists_inv hf hd
  rw [hfc] at hσ hσz hr
  have hσc : Tendsto σ (𝓝 (x P)) (𝓝 (S.pt P)) := by have := hσ.continuousAt.tendsto; rwa [hσz] at this
  have hev : ∀ᶠ w in 𝓝 (x P), AnalyticAt ℂ σ w ∧ σ w ∈ (chartAt ℂ P).target ∧ f (σ w) = w ∧
      AnalyticAt ℂ f (σ w) := by
    filter_upwards [hσ.eventually_analyticAt, hσc.eventually ((chartAt ℂ P).open_target.mem_nhds (pt_mem P)),
      hr, hσc.eventually hf.eventually_analyticAt] with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 hev
  have hxψ : ∀ w ∈ U, x (S.loc P (σ w)) = w := fun w hw => by
    have := (hU w hw).2.2.1
    simpa [hfdef, chartCoeff_type_zero_zero] using this
  have hpar : S.Param (S.loc P ∘ σ) U := by
    refine ⟨hUo, ?_, ?_, ?_⟩
    · intro u hu v hv e
      have e' := congrArg x e
      simp only [Function.comp_apply] at e'
      rw [hxψ u hu, hxψ v hv] at e'
      exact e'
    · intro w hw
      exact (((chartAt ℂ P).continuousAt_symm (hU w hw).2.1).comp (hU w hw).1.continuousAt).continuousWithinAt
    · intro w hw
      show AnalyticAt ℂ ((chartAt ℂ (S.loc P (σ w)) ∘ S.loc P) ∘ σ) w
      exact AnalyticAt.comp_of_eq (analyticAt_chart_transition P _ (hU w hw).2.1 (mem_chart_source ℂ _)) (hU w hw).1 rfl
  refine ⟨S.loc P ∘ σ, U, hpar, hxU, ?_, fun z hz => ⟨hxψ z hz, ?_⟩⟩
  · simp [hσz, loc_pt]
  · have hhol : S.HolAt 0 x ((S.loc P ∘ σ) z) := (basic_holAt_loc (hU z hz).2.1).2 (hU z hz).2.2.2
    rw [basic_del_jac hpar hz hhol]
    have e : (fun u => x ((S.loc P ∘ σ) u)) =ᶠ[𝓝 z] id := by
      filter_upwards [hUo.mem_nhds hz] with u hu using hxψ u hu
    rw [e.deriv_eq, deriv_id]

end Surf
end AbcNumberFields.Torelli
