import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace DbarEquationLocal

private lemma contDiff_of_support {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ f z) (hs : ∀ z, f z ≠ 0 → z ∈ ball (0 : ℂ) (r / 2)) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) r
  · exact hf z hz
  · have hz' : r / 2 < ‖z‖ := by
      rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
    have e : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with u hu
      by_contra h
      have h' := hs u h
      rw [mem_ball, dist_zero_right] at h'
      exact absurd hu (not_lt.2 h'.le)
    exact contDiffAt_const.congr_of_eventuallyEq e

private lemma hasCompactSupport_of_support {f : ℂ → ℂ} {r : ℝ}
    (hs : ∀ z, f z ≠ 0 → z ∈ ball (0 : ℂ) (r / 2)) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 (r / 2)) fun z hz => by
    by_contra h
    exact hz (ball_subset_closedBall (hs z h))

private lemma analyticAt_of_far {v g : ℂ → ℂ} {r : ℝ} (hv : ContDiff ℝ ∞ v)
    (hdv : ∀ z, dzBar v z = g z) (hs : ∀ z, g z ≠ 0 → z ∈ ball (0 : ℂ) (r / 2)) {z : ℂ}
    (hz : r / 2 < ‖z‖) : AnalyticAt ℂ v z := by
  apply analyticAt_of_dzBar_eq_zero
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu
  refine ⟨hv.differentiable (by simp) u, ?_⟩
  rw [hdv]
  by_contra h
  have h' := hs u h
  rw [mem_ball, dist_zero_right] at h'
  exact absurd hu (not_lt.2 h'.le)

private lemma meromorphicAt_comp_of_neg {v F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hv : ∀ w, R < ‖w‖ → AnalyticAt ℂ v w) (hlim : Tendsto v (cocompact ℂ) (𝓝 0))
    (hF : MeromorphicAt F c) (ho : meromorphicOrderAt F c < 0) :
    MeromorphicAt (fun u => v (F u)) c := by
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg ho
  have hfar : ∀ᶠ u in 𝓝[≠] c, R < ‖F u‖ :=
    ht.eventually (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R))
  have h0 : Tendsto (fun u => v (F u)) (𝓝[≠] c) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact] at hlim
    exact hlim.comp ht
  have hG : AnalyticAt ℂ (Function.update (fun u => v (F u)) c 0) c := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hfar, hF.eventually_analyticAt, self_mem_nhdsWithin] with u hu hFu hne
      have e : Function.update (fun u => v (F u)) c 0 =ᶠ[𝓝 u] fun u => v (F u) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hne] with w hw
        exact Function.update_of_ne (by simpa using hw) _ _
      exact ((hv _ hu).comp hFu).differentiableAt.congr_of_eventuallyEq e
    · rw [continuousAt_update_same]
      exact h0
  refine hG.meromorphicAt.congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Function.update_of_ne (by simpa using hu) _ _

private lemma merAt_comp {S : Surf} {x : S.C → ℂ} {v : ℂ → ℂ} {R : ℝ} {P : S.C}
    (hv : ∀ w, R < ‖w‖ → AnalyticAt ℂ v w) (hlim : Tendsto v (cocompact ℂ) (𝓝 0))
    (hx : S.Nice 0 x) (hP : S.HolAt 0 x P → R < ‖x P‖) : S.IsMeromorphicTensorAt 0 (fun Q => v (x Q)) P := by
  by_cases h : S.HolAt 0 x P
  · exact (Surf.HolAt.comp (hv _ (hP h)) h).merAt
  · have ho : S.ord 0 x P < 0 := lt_of_not_ge fun h' => h (hx.2 P h')
    have hm := hx.1 P
    unfold Surf.IsMeromorphicTensorAt at hm ⊢
    unfold Surf.ord at ho
    rw [Surf.chartCoeff_type_zero_zero] at hm ho ⊢
    exact meromorphicAt_comp_of_neg hv hlim hm ho

private lemma smoothAt_and_delBar_sum_eq {S : Surf} {p : ℤ} {n : ℕ} {x y : S.C → ℂ} {v : ℕ → ℂ → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) {P : S.C}
    (hx : S.HolAt 0 x P) (hy : S.HolAt 0 y P) (h0 : S.del 0 x P ≠ 0) :
    S.SmoothAt p 0 (fun Q => (∑ j ∈ Finset.range n, v j (x Q) * y Q ^ j) * S.del 0 x Q ^ p) P ∧
    S.delBar₂ p (fun Q => (∑ j ∈ Finset.range n, v j (x Q) * y Q ^ j) * S.del 0 x Q ^ p) P =
      (∑ j ∈ Finset.range n, dzBar (v j) (x P) * y P ^ j) * conj (S.del 0 x P) * S.del 0 x P ^ p := by
  have hyj : ∀ (j : ℕ) {Q}, S.HolAt 0 y Q → S.HolAt 0 (fun Q => y Q ^ j) Q := fun j _ h =>
    Surf.HolAt.comp ((differentiable_pow j).analyticAt _) h
  have hvj : ∀ (j m : ℕ) {Q}, S.HolAt 0 x Q → S.SurfaceContDiffAt m 0 0 (fun Q => v j (x Q)) Q := fun j m _ h =>
    Surf.SurfaceContDiffAt.comp ((hv j).contDiffAt.of_le (by exact_mod_cast le_top)) (h.smoothAt.surfaceContDiffAt_of_smoothAt m)
  have hterm : ∀ (j m : ℕ) {Q}, S.HolAt 0 x Q → S.HolAt 0 y Q →
      S.SurfaceContDiffAt m 0 0 (fun Q => v j (x Q) * y Q ^ j) Q := fun j m _ hxQ hyQ =>
    Surf.SurfaceContDiffAt.fun_mul (hvj j m hxQ) ((hyj j hyQ).smoothAt.surfaceContDiffAt_of_smoothAt m)
  have hh : S.SmoothAt 0 0 (fun Q => ∑ j ∈ Finset.range n, v j (x Q) * y Q ^ j) P :=
    Surf.smoothAt_of_surfaceContDiffAt (by
      filter_upwards [hx.eventually, hy.eventually] with Q hxQ hyQ m
      exact Surf.SurfaceContDiffAt.sum _ _ fun j _ => hterm j m hxQ hyQ)
  have hw : S.HolAt p (fun Q => S.del 0 x Q ^ p) P := by
    have e : S.rd p 0 (fun Q => S.del 0 x Q ^ p) P = S.rd 1 0 (S.del 0 x) P ^ p := by
      funext u
      simp [Surf.rd, Surf.pull, mul_zpow]
    unfold Surf.HolAt
    rw [e]
    exact hx.del.zpow (by rwa [Surf.chartCoeff_center])
  refine ⟨Surf.SmoothAt.fun_mul hh hw.smoothAt, ?_⟩
  have e1 := Surf.delBar_mul₂ (p := 0) (p' := p) (hh.surfaceContDiffAt_of_smoothAt 1) (hw.smoothAt.surfaceContDiffAt_of_smoothAt 1)
  rw [zero_add] at e1
  rw [e1, hw.delBar_eq_zero_of_holAt, mul_zero, add_zero,
    Surf.delBar_sum₂ _ (fun j Q => v j (x Q) * y Q ^ j) fun j _ => hterm j 1 hx hy]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 := Surf.delBar_mul₂ (p := 0) (p' := 0) (hvj j 1 hx) ((hyj j hy).smoothAt.surfaceContDiffAt_of_smoothAt 1)
  rw [add_zero] at e2
  rw [e2, (hyj j hy).delBar_eq_zero_of_holAt, mul_zero, add_zero,
    Surf.delBar_comp ((hv j).differentiable (by simp) _) hx]
  ring

private lemma del_mul_jac {S : Surf} {x : S.C → ℂ} {ψ : ℂ → S.C} {r : ℝ}
    (hψ : S.Param ψ (ball 0 r)) (hxψ : ∀ z ∈ ball (0 : ℂ) r, x (ψ z) = z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : S.del 0 x (ψ z) * S.jac ψ z = 1 := by
  have e := hψ.pull_del (a := x) (q := 0) hz
  rw [Surf.pull_zero] at e
  have e' : (fun u => x (ψ u)) =ᶠ[𝓝 z] fun u => u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu
    exact hxψ u hu
  have h1 : dz (fun u : ℂ => u) z = 1 := by
    rw [dz_eq_deriv_of_holomorphic (f := fun u : ℂ => u) differentiableAt_fun_id, deriv_id'']
  rw [wirtingerDz_congr e', h1] at e
  simpa [Surf.pull] using e

end DbarEquationLocal

open DbarEquationLocal in
theorem localDelBarSolutionLemmas_holds : LocalDelBarSolutionLemmasOf := by
  classical
  intro _
  refine ⟨fun {S} hS p Q => ?_⟩
  obtain ⟨x, y, ψ, r, n, k, hr, hx, hy, hψ, hψ0, hxψ, hk, hsh⟩ := hS.sheet Q
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  refine ⟨ψ '' ball 0 (r / 2), ?_, fun β hβ hsupp => ?_⟩
  · rw [← hψ0, ← hψ.map_nhds (mem_ball_self hr)]
    exact image_mem_map (ball_mem_nhds 0 hr2)
  have hβs : ∀ P, β P ≠ 0 → ∃ z ∈ ball (0 : ℂ) (r / 2), ψ z = P := fun P hP =>
    hsupp (subset_tsupport _ hP)
  set f : ℂ → ℂ := fun z => if z ∈ ball (0 : ℂ) r then S.pull p 1 β ψ z else 0 with hf_def
  have hfs : ∀ z, f z ≠ 0 → z ∈ ball (0 : ℂ) (r / 2) := by
    intro z hz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · simp only [hf_def, hzr, ite_true] at hz
      have hβz : β (ψ z) ≠ 0 := by
        intro h0
        apply hz
        simp [Surf.pull, h0]
      obtain ⟨z', hz', he⟩ := hβs _ hβz
      rwa [← hψ.inj (hsub hz') hzr he]
    · exact absurd (ite_eq_right hzr) hz
  have hfc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ f z := by
    intro z hz
    have h1 := ((hψ.smoothAt_iff hz).1 (hβ (ψ z))).self_of_nhds
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu
    exact ite_eq_left hu
  set g : ℕ → ℂ → ℂ := fun j z => k j z * f z with hg_def
  have hgs : ∀ j z, g j z ≠ 0 → z ∈ ball (0 : ℂ) (r / 2) := fun j z hz =>
    hfs z (right_ne_zero_of_mul hz)
  have hgc : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_of_support hr
    (fun z hz => ((hk j z hz).contDiffAt.restrict_scalars ℝ).mul (hfc z hz)) (hgs j)
  choose v hv hdv hlim using fun j => cauchy_transform (hgc j) (hasCompactSupport_of_support (hgs j))
  set B : Set S.C := {P | ¬ (S.HolAt 0 x P ∧ S.HolAt 0 y P ∧ S.del 0 x P ≠ 0)} with hB_def
  have hdx : ∀ᶠ P in cofinite, S.del 0 x P ≠ 0 := by
    rcases Surf.IsMeromorphicTensor.zero_or_div (fun P => (hx.1 P).del) with h0 | ⟨D, hD⟩
    · exfalso
      have h1 : ∀ᶠ P in 𝓝[≠] Q, S.del 0 x P = 0 := Surf.nhdsNE_le_cofinite Q h0
      have h2 : ∀ᶠ P in 𝓝[≠] Q, P ∈ ψ '' ball 0 r := by
        apply nhdsWithin_le_nhds
        rw [← hψ0, ← hψ.map_nhds (mem_ball_self hr)]
        exact image_mem_map (ball_mem_nhds 0 hr)
      obtain ⟨P, hP1, z, hz, rfl⟩ := (h1.and h2).exists
      have h3 := del_mul_jac hψ hxψ hz
      rw [show S.del 0 x (ψ z) = 0 from hP1, zero_mul] at h3
      exact zero_ne_one h3
    · exact hD.eventually_ne
  have hB : B.Finite := by
    refine ((Filter.eventually_cofinite.1 hx.1.eventually_holAt).union
      ((Filter.eventually_cofinite.1 hy.1.eventually_holAt).union
        (Filter.eventually_cofinite.1 hdx))).subset ?_
    intro P hP
    simp only [hB_def, mem_ofPred_eq, not_and_or, not_not] at hP
    simp only [mem_union, mem_ofPred_eq]
    tauto
  set a : S.C → ℂ := fun Q => (∑ j ∈ Finset.range n, v j (x Q) * y Q ^ j) * S.del 0 x Q ^ p
    with ha_def
  refine ⟨a, hB.toFinset, fun P => S.rd p 0 a P, ⟨fun P hP => ?_, fun P hP => ?_⟩, ?_⟩
  · rw [Set.Finite.mem_toFinset] at hP
    simp only [hB_def, mem_ofPred_eq, not_not] at hP
    exact (smoothAt_and_delBar_sum_eq hv hP.1 hP.2.1 hP.2.2).1
  · refine ⟨?_, fun _ => 0, Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hP
      have hfar : S.HolAt 0 x P → r / 2 < ‖x P‖ := by
        intro h
        by_contra hle
        have hxP : x P ∈ ball (0 : ℂ) r := by
          rw [mem_ball, dist_zero_right]; linarith
        obtain ⟨h1, h2, -⟩ := hsh P h hxP
        exact hP ⟨h, h1, h2⟩
      have hh : S.IsMeromorphicTensorAt 0 (fun Q => ∑ j ∈ Finset.range n, v j (x Q) * y Q ^ j) P :=
        Surf.IsMeromorphicTensorAt.sum _ _ fun j _ => Surf.IsMeromorphicTensorAt.fun_mul
          (merAt_comp (fun w hw => analyticAt_of_far (hv j) (hdv j) (hgs j) hw) (hlim j) hx hfar)
          (by simpa using (hy.1 P).zpow (j : ℤ))
      have hw : S.IsMeromorphicTensorAt p (fun Q => S.del 0 x Q ^ p) P := by
        simpa using (hx.1 P).del.zpow p
      exact Surf.IsMeromorphicTensorAt.fun_mul hh hw
    · exact Eventually.of_forall fun _ => by simp
  · filter_upwards [hB.compl_mem_cofinite] with P hP
    simp only [hB_def, mem_compl_iff, mem_ofPred_eq, not_not] at hP
    rw [(smoothAt_and_delBar_sum_eq hv hP.1 hP.2.1 hP.2.2).2]
    simp only [hdv, hg_def]
    have e : ∑ j ∈ Finset.range n, k j (x P) * f (x P) * y P ^ j =
        f (x P) * ∑ j ∈ Finset.range n, k j (x P) * y P ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    by_cases hxP : x P ∈ ball (0 : ℂ) r
    · rw [(hsh P hP.1 hxP).2.2]
      by_cases hPψ : P ∈ ψ '' ball 0 r
      · obtain ⟨z, hz, rfl⟩ := hPψ
        have hJ := hψ.jac_ne hz
        have hd : S.del 0 x (ψ z) = (S.jac ψ z)⁻¹ := eq_inv_of_mul_eq_one_left (del_mul_jac hψ hxψ hz)
        rw [indicator_of_mem (mem_image_of_mem ψ hz), hd, hxψ z hz]
        simp only [hf_def, hz, ite_true, Surf.pull, Pi.one_apply, mul_one, map_inv₀, zpow_one,
          inv_zpow']
        have hJp : S.jac ψ z ^ p ≠ 0 := zpow_ne_zero _ hJ
        have hJc : conj (S.jac ψ z) ≠ 0 := (map_ne_zero _).2 hJ
        field_simp
        rw [mul_assoc, ← zpow_add₀ hJ]
        simp
      · rw [indicator_of_notMem hPψ, mul_zero, zero_mul, zero_mul]
        by_contra h
        obtain ⟨z, hz, rfl⟩ := hβs P (Ne.symm h)
        exact hPψ (mem_image_of_mem ψ (hsub hz))
    · have hf0 : f (x P) = 0 := ite_eq_right hxP
      rw [hf0, zero_mul, zero_mul, zero_mul]
      by_contra h
      obtain ⟨z, hz, rfl⟩ := hβs P (Ne.symm h)
      exact hxP (by rw [hxψ z (hsub hz)]; exact hsub hz)

end AbcNumberFields.Torelli
