import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

section Plane
variable {τ f g : ℂ → ℂ} {z : ℂ}

theorem analyticAt_comp_mul_iff (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) :
    AnalyticAt ℂ (fun u => f (τ u) * g u) z ↔ AnalyticAt ℂ f (τ z) := by
  constructor
  · intro h
    have h1 : AnalyticAt ℂ (fun u => (f (τ u) * g u) * (g u)⁻¹) z := h.mul (hg.inv hg0)
    have h2 : AnalyticAt ℂ (f ∘ τ) z := h1.congr (by
      filter_upwards [hg.continuousAt.eventually_ne hg0] with u hu
      simp [hu])
    exact (analyticAt_comp_iff_of_deriv_ne_zero hτ h0).1 h2
  · intro h
    exact (h.comp hτ).mul hg

theorem meromorphicAt_comp_mul_iff (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) :
    MeromorphicAt (fun u => f (τ u) * g u) z ↔ MeromorphicAt f (τ z) := by
  have e : (fun u => f (τ u) * g u) = g • (f ∘ τ) := by funext u; simp [mul_comm]
  rw [e, meromorphicAt_smul_iff_of_ne_zero hg hg0, meromorphicAt_comp_iff_of_deriv_ne_zero hτ h0]

theorem basic_ord_comp (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) :
    meromorphicOrderAt (fun u => f (τ u) * g u) z = meromorphicOrderAt f (τ z) := by
  have e : (fun u => f (τ u) * g u) = g • (f ∘ τ) := by funext u; simp [mul_comm]
  rw [e, meromorphicOrderAt_smul_of_ne_zero hg hg0, meromorphicOrderAt_comp_of_deriv_ne_zero hτ h0]

theorem basic_exists_inv (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) : ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ (τ z) ∧
    σ (τ z) = z ∧ (∀ᶠ u in 𝓝 z, σ (τ u) = u) ∧ (∀ᶠ w in 𝓝 (τ z), τ (σ w) = w) := by
  refine ⟨_, hτ.analyticAt_localInverse h0, ?_, ?_, ?_⟩
  · exact HasStrictFDerivAt.localInverse_apply_image ..
  · exact HasStrictDerivAt.eventually_left_inverse ..
  · exact HasStrictDerivAt.eventually_right_inverse ..

theorem basic_map_nhds (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) : map τ (𝓝 z) = 𝓝 (τ z) :=
  HasStrictDerivAt.map_nhds_eq hτ.hasStrictDerivAt h0

theorem contDiffAt_comp_mul_iff {n : WithTop ℕ∞} (hτ : AnalyticAt ℂ τ z) (h0 : deriv τ z ≠ 0) (hg : ContDiffAt ℝ n g z)
    (hg0 : g z ≠ 0) : ContDiffAt ℝ n (fun u => f (τ u) * g u) z ↔ ContDiffAt ℝ n f (τ z) := by
  have hτr : ∀ {w : ℂ} {k : ℂ → ℂ}, AnalyticAt ℂ k w → ContDiffAt ℝ n k w := fun {w k} hk =>
    (hk.contDiffAt.restrict_scalars ℝ).of_le le_top
  constructor
  · intro h
    obtain ⟨σ, hσ, hσz, hl, hr⟩ := basic_exists_inv hτ h0
    have h1 : ContDiffAt ℝ n (fun u => (f (τ u) * g u) * (g u)⁻¹) z := h.mul (hg.inv hg0)
    have h2 : ContDiffAt ℝ n (fun w => (f (τ (σ w)) * g (σ w)) * (g (σ w))⁻¹) (τ z) := by
      have h1' : ContDiffAt ℝ n (fun u => (f (τ u) * g u) * (g u)⁻¹) (σ (τ z)) := by rw [hσz]; exact h1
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

end Plane

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem loc_pt (P : S.C) : S.loc P (S.pt P) = P := (chartAt ℂ P).left_inv (mem_chart_source ℂ P)
theorem pt_mem (P : S.C) : S.pt P ∈ (chartAt ℂ P).target := (chartAt ℂ P).map_source (mem_chart_source ℂ P)

theorem basic_chart_loc {P : S.C} {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) : chartAt ℂ P (S.loc P z) = z :=
  (chartAt ℂ P).right_inv hz

theorem basic_loc_mem {P : S.C} {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) : S.loc P z ∈ (chartAt ℂ P).source :=
  (chartAt ℂ P).map_target hz

theorem analyticAt_chart_transition (P Q : S.C) {z : ℂ} (hz : z ∈ (chartAt ℂ P).target)
    (hQ : S.loc P z ∈ (chartAt ℂ Q).source) : AnalyticAt ℂ (chartAt ℂ Q ∘ S.loc P) z := by
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ P) (chart_mem_atlas ℂ Q)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  have h1 := h.1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ] at h1
  have hs : z ∈ ((chartAt ℂ P).symm ≫ₕ chartAt ℂ Q).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨hz, hQ⟩
  have := (h1.contDiffAt (((chartAt ℂ P).symm ≫ₕ chartAt ℂ Q).open_source.mem_nhds hs)).analyticAt
  simpa [OpenPartialHomeomorph.coe_trans, loc] using this

theorem param_loc (P : S.C) : S.Param (S.loc P) (chartAt ℂ P).target where
  isOpen := (chartAt ℂ P).open_target
  inj := by unfold loc; exact (chartAt ℂ P).symm.injOn
  cont := (chartAt ℂ P).continuousOn_symm
  an z hz := analyticAt_chart_transition P _ hz (mem_chart_source ℂ _)

theorem jac_loc_pt (P : S.C) : S.jac (S.loc P) (S.pt P) = 1 := by
  unfold jac
  rw [loc_pt]
  have : (chartAt ℂ P ∘ S.loc P) =ᶠ[𝓝 (S.pt P)] id :=
    (chartAt ℂ P).eventually_right_inverse (pt_mem P)
  rw [this.deriv_eq, deriv_id]

theorem chartCoeff_center (p q : ℤ) (a : S.C → ℂ) (P : S.C) : S.rd p q a P (S.pt P) = a P := by
  simp [rd, pull, jac_loc_pt, loc_pt]

theorem pull_zero (a : S.C → ℂ) (ψ : ℂ → S.C) : S.pull 0 0 a ψ = fun u => a (ψ u) := by
  funext u; simp [pull]

theorem chartCoeff_type_zero_zero (a : S.C → ℂ) (P : S.C) : S.rd 0 0 a P = fun u => a (S.loc P u) := by
  funext u; simp [rd, pull]

theorem map_loc_nhds (P : S.C) : map (S.loc P) (𝓝 (S.pt P)) = 𝓝 P := by
  have := (chartAt ℂ P).symm.map_nhds_eq (x := S.pt P) (by simpa using pt_mem P)
  rwa [show (chartAt ℂ P).symm (S.pt P) = P from loc_pt P] at this

theorem basic_tendsto_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} {s : Set X}
    (hs : s ∈ 𝓝 x) (hi : InjOn f s) (hc : ContinuousAt f x) : Tendsto f (𝓝[≠] x) (𝓝[≠] (f x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with y hy hys
  exact fun h => hy (hi hys (mem_of_mem_nhds hs) h)

theorem map_loc_nhdsNE (P : S.C) : map (S.loc P) (𝓝[≠] (S.pt P)) = 𝓝[≠] P := by
  apply le_antisymm
  · have := basic_tendsto_ne ((chartAt ℂ P).open_target.mem_nhds (pt_mem P)) (param_loc P).inj
      ((chartAt ℂ P).continuousAt_symm (pt_mem P))
    rwa [loc_pt] at this
  · have h2 : Tendsto (chartAt ℂ P) (𝓝[≠] P) (𝓝[≠] (S.pt P)) :=
      basic_tendsto_ne ((chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P)) (chartAt ℂ P).injOn
        ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P))
    calc 𝓝[≠] P = map (S.loc P) (map (chartAt ℂ P) (𝓝[≠] P)) := by
          rw [Filter.map_map]
          conv_lhs => rw [← Filter.map_id (f := 𝓝[≠] P)]
          refine Filter.map_congr ?_
          filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ P).eventually_left_inverse (mem_chart_source ℂ P))]
            with y hy
          exact hy.symm
      _ ≤ map (S.loc P) (𝓝[≠] (S.pt P)) := map_mono h2

instance : SecondCountableTopology S.C := ChartedSpace.secondCountable_of_sigmaCompact ℂ S.C

instance (P : S.C) : (𝓝[≠] P).NeBot := by
  rw [← map_loc_nhdsNE P]; infer_instance

theorem nhdsNE_le_cofinite (P : S.C) : 𝓝[≠] P ≤ cofinite := by
  intro T hT
  have hf : (Tᶜ \ {P}).Finite := (Filter.mem_cofinite.1 hT).subset sdiff_subset
  have : (Tᶜ \ {P})ᶜ ∈ 𝓝 P := hf.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with Q h1 h2
  by_contra h3
  exact h1 ⟨h3, h2⟩

theorem eventually_cofinite_iff {r : S.C → Prop} : (∀ᶠ Q in cofinite, r Q) ↔ ∀ P, ∀ᶠ Q in 𝓝[≠] P, r Q := by
  refine ⟨fun h P => nhdsNE_le_cofinite P h, fun h => ?_⟩
  have h' : ∀ P, ∃ V ∈ 𝓝 P, ∀ Q ∈ V, Q ≠ P → r Q := fun P => by
    have := h P
    rw [eventually_nhdsWithin_iff] at this
    exact ⟨_, this, fun Q hQ hne => hQ hne⟩
  choose V hV hr using h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun P _ => hV P)
  refine Filter.mem_cofinite.2 ((t.finite_toSet).subset ?_)
  intro Q hQ
  obtain ⟨P, hP, hQP⟩ := mem_iUnion₂.1 (ht.2 (mem_univ Q))
  by_contra hne
  exact hQ (hr P Q hQP (fun e => hne (e ▸ hP)))

theorem dense_compl {T : Set S.C} (hT : T.Countable) : Dense Tᶜ := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨P, hP⟩
  set W := chartAt ℂ P '' (V ∩ (chartAt ℂ P).source)
  have hW : IsOpen W := (chartAt ℂ P).isOpen_image_of_subset_source (hV.inter (chartAt ℂ P).open_source)
    inter_subset_right
  have hd := (hT.image (chartAt ℂ P)).dense_compl ℝ
  obtain ⟨w, hwW, hwT⟩ := hd.inter_open_nonempty W hW ⟨_, P, ⟨hP, mem_chart_source ℂ P⟩, rfl⟩
  obtain ⟨Q, ⟨hQV, _⟩, rfl⟩ := hwW
  exact ⟨Q, hQV, fun hQ => hwT ⟨Q, hQ, rfl⟩⟩

instance : Uncountable S.C := by
  by_contra h
  rw [not_uncountable_iff] at h
  obtain ⟨x, hx⟩ := (dense_compl (S := S) (Set.countable_univ (α := S.C))).nonempty
  simp at hx

end Surf
end AbcNumberFields.Torelli
