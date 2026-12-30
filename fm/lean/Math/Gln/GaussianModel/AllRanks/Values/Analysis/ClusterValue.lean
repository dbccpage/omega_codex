import Gln.GaussianModel.AllRanks.Values.Analysis.Caps
import Gln.GaussianModel.AllRanks.Values.Analysis.CountableQuotients
import Gln.GaussianModel.AllRanks.Chain.Blocks.Bochner

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set
open Ball hiding Linked
open Space (L)

theorem integral_convolution_green {n} (R : Radii n) {τ : Test (Fin n) ℝ} (k : HasCompactSupport τ) (φ : Test (Fin n) ℝ) (s t) :
    ∫ x, cv (Test.reflect φ) τ x ∂ R.green s t = ∫ u, τ u * ∫ v, φ (u + v) ∂ R.green s t := by
  have b : Chain.Blocks.Bounded (R.green s t) := fun _ k => ⟨_, (R.le_length k).choose_spec s t⟩
  have c : Cont (Chain.Blocks.integralOf b.integrates) := fun _ z => (b.abs_integral_le z).imp fun _ ⟨C, _, h⟩ => ⟨C, h⟩
  have e := R.green_act (-1) s t
  rw [R.act_neg, R.act_neg] at e
  rw [convolution_comm₂]
  refine (c.cv k _).trans (integral_congr_ae (.of_forall fun u => congrArg (τ u * ·) ?_))
  conv_rhs => rw [← e, integral_map (continuous_const_smul _).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp [Chain.Blocks.integralOf, sub_eq_add_neg]

variable {X : Type} [Space X] (g : Green X) {d : Linked (Space.n X)} {G : Test (Fin (Space.n X)) ℝ →ₗ[ℝ] ℝ}

theorem passes (c : Cont G) (h : d.Holds L G) : Passes g.green G d := fun kτ φ k z => by
  obtain ⟨W, W', a, ⟨p, p', q⟩, v⟩ := h
  let ψ : CompactlySupportedFunctions (Space.n X) := ⟨⟨φ, φ.continuous⟩, k⟩
  let Y (k) := conv (avg ψ) (W k) - conv (avg ψ) (W' k)
  have dom : Dominated g Y := (dominated g p ψ).sub (dominated g p' ψ)
  have set {x} (m : Misses ψ d.poles x) : UniformlyCauchyAt Y x := (settles p m).of_le (settles p' m) fun _ _ _ _ => by
    simp only [Y, ContinuousMap.sub_apply]; rw [sub_sub_sub_comm]; exact abs_sub ..
  have top {ε} := dom.top (ε := ε) (set misses_far) (by simp [Y, avg_one, ψ, z])
  have lim {s t} (l : s ≤ t) : Tendsto (fun k => g.ω s (Y k) - g.ω t (Y k)) atTop (𝓝 (∫ x, cv (Test.reflect φ) d.div x ∂g.green s t)) := by
    convert q (P (g.ω s - g.ω t) ψ) using 2 with k
    · have i := isPot_laplacian_of_mem_domain (sub_mem (p.mem k) (p'.mem k))
      rw [← i.eq, P_def, laplacian_apply_potential ((g.good l).linked ψ) i.mem, mul_swap, Ball.mul_apply, map_sub (conv _)]; rfl
    · simp only [integral_convolution_green g.toRadii kτ, show ∀ u : V X, L.shift (L.tor u) L.zero = tor u from fun _ => rfl, g.P_tor _ _ l, d.div_eq]; rfl
  refine ⟨?_, fun m ε e => ?_⟩
  · obtain ⟨M, b⟩ := dom.bounded 0
    refine ⟨M + 1, ((top one_pos).and_eventually (eventually_ge_atTop 0)).mono fun t ⟨a, l⟩ => le_of_tendsto' (lim l) fun k => ?_⟩
    linarith [(abs_le.1 (a k)).1, (abs_le.1 ((abs_le_norm _ 0).trans (b k))).2, conv_zero (g.ω 0) (Y k)]
  replace m := misses_zero (φ := ψ) m
  have val : Tendsto (fun k => Y k 0) atTop (𝓝 (G (cv (Test.reflect φ) d.div))) := by
    obtain ⟨b, i, l⟩ := exists_majorant p m
    obtain ⟨b', i', l'⟩ := exists_majorant p' m
    convert tendsto_integral_of_dominated_convergence (F := fun k u => φ u * (W k - W' k) (tor u))
      (f := fun u => φ u * (G (Test.translate (-u) d.div) + a)) _ (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (i.add i') (fun k => ?_) ?_ using 2 with k
    · exact .trans (by simp [Y]) (avg_apply ψ (W k - W' k))
    · simp only [mul_add]
      rw [integral_add (by exact ψ.integrable_mul ((c.continuous _).comp continuous_neg)) (φ.integrable.mul_const a), integral_mul_const, z,
        c.cv (by exact compact_dilate k _), ← integral_neg_eq_self]
      simp
    · filter_upwards [l, l'] with u l l'
      rw [ContinuousMap.sub_apply, mul_sub]; exact norm_sub_le_of_le (l k) (l' k)
    · filter_upwards [v] with u v
      by_cases z : φ u = 0
      · simp [z]
      · exact (v fun i => m u (subset_closure z) u i (add_zero _).symm).const_mul _
  obtain ⟨O, o, b⟩ := dom.bot (set m) (half_pos e)
  refine b.mono fun s b => ((top (half_pos e)).and_eventually (eventually_ge_atTop s)).mono fun t ⟨a, l⟩ => le_of_tendsto' ((lim l).sub val).abs fun k => ?_
  grw [sub_right_comm, abs_sub, a, ← conv_zero, b k 0 (mem_of_mem_nhds o), add_halves]

end Grand.Value.Analysis
