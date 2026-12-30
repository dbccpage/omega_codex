import Gln.GaussianModel.ArthurParameters.Satake.Defs
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Product

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Bound
open NumberField IsDedekindDomain Filter Topology
variable {ι n m : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {C : Cartan ι} (G : Chevalley C n)
  (V : DualRep C m) (P : Matrix m m ℂ) (d : ℕ)

def Gaps : Prop := ∀ p k : ℕ, p.Prime → ∃ c : ℝ, ∀ᶠ q in atTop, ∀ g, V.LengthLe P q g k → ∃ U ∈ 𝓝 g, ∃ r₀ : ℕ,
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)), (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = q → r₀ ≤ v.asIdeal.ramificationIdx ℤ →
    ∀ a b : ℝ, c * q ^ (k + d) ≤ a → a < b → ∃ t ∈ Set.Ioo a b, ∀ g ∈ U, G.InSpectrum v g → ‖(V.torus g * P).trace‖ ^ 2 ≠ t

variable {G V P d}

theorem traces_of_gaps (h : Satake.IsTuned V P)
    (gaps : ∀ (m : Type) [Fintype m] [DecidableEq m] (V : DualRep (C.times C) m) (P), Satake.IsCut V P → Gaps (G.times G) V P d) : G.TraceBound V P d := by
  obtain ⟨_, _, _, V', P', τ, t, cut, cτ, unitary, ct, pos, moves, trace, -, length⟩ := h
  intro p k prime
  obtain ⟨c, h⟩ := gaps _ V' P' cut p k prime
  refine ⟨√|c| / t 0, eventually_atTop.1 ?_⟩
  filter_upwards [h, eventually_gt_atTop 1] with q h lt g l
  obtain ⟨U, mem, r₀, h⟩ := h _ (length q g k lt l)
  refine ⟨r₀, fun E _ _ v a b e spec => not_lt.1 fun no => ?_⟩
  set T := ‖(V.torus g * P).trace‖
  have posT : 0 < T := no.trans_le' (by positivity)
  have large : c * q ^ (k + d) < (t 0 * T) ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀' pos] at no
    refine (pow_lt_pow_left₀ no (by positivity) two_ne_zero).trans_le' ?_
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (abs_nonneg c), Real.sq_sqrt q.cast_nonneg]
    gcongr; exact le_abs_self c
  have cf : Continuous fun r => (t r * T) ^ 2 := by fun_prop
  have cg : Continuous fun r => Sum.elim g (τ r) := continuous_pi (Sum.rec (fun _ => continuous_const) (continuous_pi_iff.1 cτ))
  obtain ⟨ε, small, near⟩ := Metric.eventually_nhds_iff_ball.1 (((cg.tendsto 0).eventually_mem mem).and
    (((ct.tendsto 0).eventually_const_lt pos).and ((cf.tendsto 0).eventually_const_lt large)))
  obtain ⟨r, ne, m⟩ := (moves.and_eventually (Metric.ball_mem_nhds 0 small)).exists
  obtain ⟨x, between, h⟩ := h E v a b e _ (max ((t r * T) ^ 2) ((t 0 * T) ^ 2)) (le_min (near r m).2.2.le large.le) (min_lt_max.2 fun e =>
    ne (mul_right_cancel₀ posT.ne' ((sq_eq_sq₀ (mul_pos (near r m).2.1 posT).le (by positivity)).1 e)))
  obtain ⟨r, m, rfl⟩ := ((convex_ball (0 : ℝ) ε).isPreconnected.image _ cf.continuousOn).ordConnected.uIcc_subset ⟨r, m, rfl⟩
    ⟨0, Metric.mem_ball_self small, rfl⟩ (Set.Ioo_subset_Icc_self between)
  exact h _ (near r m).1 (spec.times (G.inSpectrum_of_tempered v (unitary r))) (by simp [trace, mul_pow, T])

theorem traces_sum (S : List _) (h : ∀ Q ∈ S, P * Q = Q ∧ G.TraceBound V Q d) (e : S.sum = P) : G.TraceBound V P d := fun p k prime => by
  choose! c b using fun Q m => ((h Q m).2 p k prime).imp fun _ => eventually_atTop.2
  refine ⟨(S.map c).sum, eventually_atTop.1 ?_⟩
  filter_upwards [S.finite_toSet.eventually_all.2 b] with q b g l
  choose! r b using fun Q m => b Q m g fun X s => by rw [← (h Q m).1, ← mul_assoc, l X s, zero_mul]
  refine ⟨(S.map r).sum, fun E _ _ v x y z spec => ?_⟩
  have (Q : _) (m : Q ∈ S) := b Q m E v x y ((List.le_sum_of_mem (List.mem_map_of_mem m)).trans z) spec
  rw [← e]
  clear * - this
  induction S with
  | nil => simp
  | cons Q S ih => simpa [mul_add, add_mul] using norm_add_le_of_le (this Q (by simp)) (ih (by simp_all))

end ArthurParameters.Bound
