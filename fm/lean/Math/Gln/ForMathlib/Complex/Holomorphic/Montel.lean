import Gln.ForMathlib.Complex.Holomorphic.Cauchy
import Gln.ForMathlib.Topology.Ultralimit

open Asymptotics Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {U : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {c : E}

def IsLocallyBoundedFamily (f : ι → E → F) (l : Filter ι) (U : Set E) : Prop :=
  ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ M : ℝ, ∀ᶠ i in l, DifferentiableOn ℂ (f i) V ∧ ∀ y ∈ V, ‖f i y‖ ≤ M

namespace IsLocallyBoundedFamily

variable (hf : IsLocallyBoundedFamily f l U)
include hf

theorem exists_ball (hc : c ∈ U) :
    ∃ r > 0, ∃ M, ∀ᶠ i in l, DifferentiableOn ℂ (f i) (ball c r) ∧ ∀ y ∈ ball c r, ‖f i y‖ ≤ M := by
  obtain ⟨V, hV, M, bounded⟩ := hf c hc
  obtain ⟨r, hr, subset⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨r, hr, M, bounded.mono fun i hi ↦ ⟨hi.1.mono subset, fun y hy ↦ hi.2 y (subset hy)⟩⟩

theorem tendsto_prod (hc : c ∈ U) {a : F}
    (lim : Tendsto (f · c) l (𝓝 a)) : Tendsto ↿f (l ×ˢ 𝓝 c) (𝓝 a) := by
  obtain ⟨r, hr, M, bounded⟩ := hf.exists_ball hc
  have schwarz : ∀ᶠ q in l ×ˢ 𝓝 c, ‖f q.1 q.2 - f q.1 c‖ ≤ 2 * M / r * ‖q.2 - c‖ :=
    (bounded.prod_mk (ball_mem_nhds c hr)).mono fun _ ⟨⟨holomorphic, le⟩, hz⟩ ↦
      norm_sub_le_of_forall_mem_ball_norm_le holomorphic le hz
  have small : Tendsto (fun q : ι × E ↦ f q.1 q.2 - f q.1 c) (l ×ˢ 𝓝 c) (𝓝 0) :=
    squeeze_zero_norm' schwarz
      (by simpa using ((tendsto_norm_sub_self c).comp tendsto_snd).const_mul _)
  simpa using! small.add (lim.comp tendsto_fst)

theorem uniformCauchySeqOn (hU : IsCompact U) (lim : ∀ z ∈ U, Tendsto (f · z) l (𝓝 (g z))) :
    UniformCauchySeqOn f l U := by
  intro u hu
  have near (z) (hz : z ∈ U) : ∀ᶠ q in (l ×ˢ l) ×ˢ 𝓝 z, (f q.1.1 q.2, f q.1.2 q.2) ∈ u := by
    have limit : Tendsto ↿f (l ×ˢ 𝓝 z) (𝓝 (g z)) := hf.tendsto_prod hz (lim z hz)
    exact (limit.comp (tendsto_fst.prodMap tendsto_id)).prodMk_nhds
      (limit.comp (tendsto_snd.prodMap tendsto_id)) (nhds_le_uniformity _ hu)
  exact (Eventually.curry (hU.mem_prod_nhdsSet_of_forall near)).mono fun _ h ↦ h.self_of_nhdsSet

variable [FiniteDimensional ℂ E] [CompleteSpace F] [l.NeBot]

theorem differentiableAt_of_tendsto (hc : c ∈ U) (lim : ∀ᶠ z in 𝓝 c, Tendsto (f · z) l (𝓝 (g z))) :
    DifferentiableAt ℂ g c ∧ Tendsto (fun i ↦ fderiv ℂ (f i) c) l (𝓝 (fderiv ℂ g c)) := by
  obtain ⟨V, hV, M, bounded⟩ := hf c hc
  obtain ⟨r, hr, inside⟩ :=
    nhds_basis_closedBall.eventually_iff.1 ((eventually_mem_nhds_iff.2 hV).and lim)
  set K := closedBall c r
  have uniform : UniformCauchySeqOn f l K :=
    uniformCauchySeqOn (fun z hz ↦ ⟨V, (inside hz).1, M, bounded⟩) (isCompact_closedBall c r)
      fun z hz ↦ (inside hz).2
  have holomorphic : ∀ᶠ i in l, ∀ z ∈ K, DifferentiableAt ℂ (f i) z :=
    bounded.mono fun i hi z hz ↦ hi.1.differentiableAt (inside hz).1
  have derivatives : UniformCauchySeqOn (fun i ↦ fderiv ℂ (f i)) l (ball c (r / 2)) := by
    intro u hu
    obtain ⟨ε, hε, small⟩ := uniformity_basis_dist_le.mem_iff.1 hu
    filter_upwards [uniform _ (dist_mem_uniformity (ε := ε * (r / 2)) (by positivity)),
      holomorphic.prod_mk holomorphic] with (i, j) close ⟨hi, hj⟩ z hz
    have subset : ball z (r / 2) ⊆ K := (ball_half_subset z hz).trans ball_subset_closedBall
    have mem : z ∈ K := subset (mem_ball_self (half_pos hr))
    refine small (?_ : dist _ _ ≤ ε)
    calc _ = ‖fderiv ℂ (f i - f j) z‖ := by rw [dist_eq_norm, fderiv_sub (hi z mem) (hj z mem)]
      _ ≤ ε * (r / 2) / (r / 2) := norm_fderiv_le_of_forall_mem_ball_norm_le (half_pos hr)
          (fun y hy ↦ ((hi y (subset hy)).sub (hj y (subset hy))).differentiableWithinAt)
          fun y hy ↦ (mem_ball_iff_norm.1 (close y (subset hy))).le
      _ = ε := by field
  choose! g' limit using fun z hz ↦
    cauchy_map_iff_exists_tendsto.1 (derivatives.cauchy_map (x := z) hz)
  have near : ball c (r / 2) ∈ 𝓝 c := ball_mem_nhds c (half_pos hr)
  have uniformly : TendstoUniformlyOnFilter (fun i ↦ fderiv ℂ (f i)) g' l (𝓝 c) :=
    (derivatives.tendstoUniformlyOn_of_tendsto limit).tendstoUniformlyOnFilter.mono_right
      (le_principal_iff.2 near)
  have derivative : HasFDerivAt g (g' c) c := hasFDerivAt_of_tendstoUniformlyOnFilter uniformly
    ((holomorphic.prod_mk (closedBall_mem_nhds c hr)).mono fun _ ⟨h, hz⟩ ↦ (h _ hz).hasFDerivAt) lim
  exact ⟨derivative.differentiableAt, derivative.fderiv ▸ limit c (mem_of_mem_nhds near)⟩

theorem differentiableOn (hU : IsOpen U)
    (lim : ∀ z ∈ U, Tendsto (f · z) l (𝓝 (g z))) : DifferentiableOn ℂ g U :=
  fun _ hc ↦ (hf.differentiableAt_of_tendsto hc
    (eventually_of_mem (hU.mem_nhds hc) lim)).1.differentiableWithinAt

end IsLocallyBoundedFamily

variable [FiniteDimensional ℂ E]

theorem IsLocallyBoundedFamily.exists_differentiableOn_tendsto [FiniteDimensional ℂ F]
    {𝒰 : Ultrafilter ι} (hf : IsLocallyBoundedFamily f 𝒰 U) (hU : IsOpen U) :
    ∃ g, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, Tendsto (f · z) 𝒰 (𝓝 (g z)) := by
  have lim (z : E) (hz : z ∈ U) : Tendsto (f · z) 𝒰 (𝓝 (limUnder 𝒰 (f · z))) := by
    obtain ⟨V, hV, M, hM⟩ := hf z hz
    exact 𝒰.tendsto_limUnder_of_norm_le (hM.mono fun i hi ↦ hi.2 z (mem_of_mem_nhds hV))
  exact ⟨_, hf.differentiableOn hU lim, lim⟩

variable [CompleteSpace F] {b : E → ℝ}

theorem differentiableAt_tsum (hU : U ∈ 𝓝 c) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ContinuousOn b U)
    (le : ∀ z ∈ U, ∀ S : Finset ι, ∑ i ∈ S, ‖f i z‖ ≤ b z) : DifferentiableAt ℂ (∑' i, f i ·) c ∧
      ∀ v, HasSum (fun i ↦ fderiv ℂ (f i) c v) (fderiv ℂ (∑' i, f i ·) c v) := by
  obtain ⟨M, le_M⟩ := (hb.continuousAt hU).isBoundedUnder_le.eventually_le
  let s (S : Finset ι) (z) := ∑ i ∈ S, f i z
  have hs (S) : DifferentiableOn ℂ (s S) U := .fun_sum fun i _ ↦ hf i
  have bounded : IsLocallyBoundedFamily s atTop {c} :=
    forall_eq.2 ⟨_, inter_mem hU le_M, M, .of_forall
    fun S ↦ ⟨(hs S).mono inter_subset_left, fun y hy ↦
      (norm_sum_le ..).trans ((le y hy.1 S).trans hy.2)⟩⟩
  have lim (z) (hz : z ∈ U) : Tendsto (s · z) atTop (𝓝 (∑' i, f i z)) :=
    (summable_of_sum_le (fun _ ↦ norm_nonneg _) (le z hz)).of_norm.hasSum
  have termwise (S) : fderiv ℂ (s S) c = ∑ i ∈ S, fderiv ℂ (f i) c :=
    fderiv_fun_sum fun i _ ↦ (hf i).differentiableAt hU
  obtain ⟨differentiable, limit⟩ :=
    bounded.differentiableAt_of_tendsto rfl (eventually_of_mem hU lim)
  exact ⟨differentiable, fun v ↦ (ContinuousLinearMap.apply ℂ F v).hasSum (limit.congr termwise)⟩

theorem differentiableOn_tsum (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ContinuousOn b U)
    (le : ∀ z ∈ U, ∀ S : Finset ι, ∑ i ∈ S, ‖f i z‖ ≤ b z) : DifferentiableOn ℂ (∑' i, f i ·) U :=
  fun _ hc ↦ (differentiableAt_tsum (hU.mem_nhds hc) hf hb le).1.differentiableWithinAt

end SeveralVariables
