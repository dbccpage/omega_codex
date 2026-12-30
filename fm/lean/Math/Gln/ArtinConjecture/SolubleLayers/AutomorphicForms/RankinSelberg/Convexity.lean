import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Convexity.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Convexity.PhragmenLindelof
namespace ArtinSoluble.X.A12
open NumberField Filter Topology Complex ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs

theorem ConvexityBound.bound {X u Q x y t c₁ c₂ C : ℝ} {N n K : ℕ} (X1 : 1 ≤ X) (hu : u ≤ X) (Q0 : 0 ≤ Q) (hQ : Q ≤ X ^ N) (t0 : 0 ≤ t) (ht : t ≤ 4 * n)
    (x0 : 0 ≤ x) (hx : x ≤ c₁) (y0 : 0 ≤ y) (hy : y ≤ c₂ * X ^ (C * (3 * n))) (hK : 1 + 4 * N + 3 * C ≤ K) (n1 : (1 : ℝ) ≤ n) :
    u * Q ^ t * x * y ≤ |c₁| * max 1 c₂ * X ^ (K * n) := by
  have X0 := one_pos.trans_le X1
  replace hx := hx.trans (le_abs_self _)
  grw [le_max_right 1 c₂] at hy
  calc _ ≤ X * (X ^ N) ^ t * |c₁| * (max 1 c₂ * X ^ (C * (3 * n))) := by gcongr
    _ = |c₁| * max 1 c₂ * X ^ (1 + N * t + C * (3 * n)) := by rw [Real.rpow_add X0, Real.rpow_add X0, Real.rpow_one, Real.rpow_natCast_mul X0.le]; ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le X1 (by push_cast; nlinarith [N.cast_nonneg (α := ℝ)])) (by positivity)

theorem rankinSelbergConvexityBound_holds : ArtinGalois.BaseChangeLemmaOfInputs.ReductionToDeligneLocalConstants := by
  intro hL hA hT hK eul gam a ε r h F _ _ _ R
  obtain ⟨c₁, eul⟩ := eul a ε r h F R
  obtain ⟨C, gam⟩ := gam a ε r h F R
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (((|discr F| : ℤ) : ℝ) ^ (R * R)) one_lt_two
  obtain ⟨K, lt⟩ := exists_nat_gt (max 0 (1 + 4 * ((N + (R + R * (2 * R)) : ℕ) : ℝ) + 3 * C))
  rw [max_lt_iff] at lt
  refine ⟨K * 2, fun σ σ1 => ?_⟩
  obtain ⟨n, σn, nσ⟩ : ∃ n : ℕ, σ ≤ n ∧ n ≤ 2 * σ := ⟨⌈σ⌉₊, Nat.le_ceil σ, Nat.ceil_le_two_mul (by linarith)⟩
  have n1 := σ1.le.trans σn
  obtain ⟨c₂, gam⟩ := gam (3 * n) (by linarith)
  obtain ⟨c, c0, pl⟩ := ConvexityBound.strip (a := -2 * n) (b := 2) (by linarith) (K * n)
  refine ⟨c * (|c₁| * max 1 c₂), fun f g η E hf hg fR gR hη hE s sa sb => ?_⟩
  obtain ⟨η', d⟩ := LocalParameterResInd.ex_dual η
  obtain ⟨Φ, hΦ⟩ := a12_ht.exists_frobs (F := F) hT
  specialize eul f g η η' Φ hf hg fR gR hη d hΦ
  specialize gam f g η η' hf hg fR gR hη d
  have cd := ConvexityBound.cond_le hA hT hK h hf.1 hg.1 fR gR hη
  have P1 := one_le_mul_of_one_le_of_one_le (a12_ht.cond_one_le f) (a12_ht.cond_one_le g)
  generalize ArtinGalois.AutomorphicAnalyticInputs.cond f * ArtinGalois.AutomorphicAnalyticInputs.cond g = P at *
  have X2 : ∀ s : ℂ, 2 ≤ P * (2 + ‖s - 1‖) := fun s => by nlinarith only [P1, norm_nonneg (s - 1)]
  have X1 := fun s => one_le_two.trans (X2 s)
  have pole : ∀ s : ℂ, ‖s - 1‖ ^ δ f g ≤ P * (2 + ‖s - 1‖) := fun s => by unfold δ; split_ifs <;> nlinarith only [P1, norm_nonneg (s - 1)]
  specialize pl E (|c₁| * max 1 c₂ * P ^ (K * n)) (by positivity) hE.1 (ConvexityBound.finOrd hT h hf.1 hg.1 hη hE)
  simp only [mul_assoc _ (P ^ _), ← mul_pow] at pl
  refine (pl ?_ s (by linarith) sb).trans ?_; swap
  · rw [← mul_assoc, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (X1 s) (by rw [Nat.cast_mul, mul_assoc]; gcongr)) (by positivity)
  rintro z (hz | hz); swap
  · obtain ⟨x, hx, e⟩ := hE.2 Φ hΦ z (by linarith)
    rw [e, mul_comm]
    exact norm_mul_le_of_le ((((eul z hz.ge).1 x hx).trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left ..)))
      ((norm_pow ..).trans_le ((pole z).trans (le_self_pow₀ (X1 z) (mul_pos (Nat.cast_pos.1 lt.1) (Nat.one_le_cast.1 n1)).ne')))
  have lim : ∀ {u : ℂ → ℝ}, Continuous u → Tendsto u (𝓝[≠] z) (𝓝 (u z)) := fun c => c.continuousWithinAt
  refine le_of_tendsto_of_tendsto (lim hE.1.continuous.norm) (lim (u := fun s => |c₁| * max 1 c₂ * (P * (2 + ‖s - 1‖)) ^ (K * n)) (by fun_prop)) ?_
  filter_upwards [ConvexityBound.eqn hL.2.2 hT h hf.1 hg.1 hη d hE hΦ z, (lim continuous_re).eventually_le_const (u := -1) (by linarith),
    (lim continuous_re).eventually_const_le (u := -(3 * n : ℝ)) (by linarith)] with s e l u
  obtain ⟨x, hx, e⟩ := e (by linarith)
  have Q0 : 0 ≤ ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) := finprod_nonneg fun v => pow_nonneg (zero_le_one.trans (EpsilonGammaBounds.q_one v)) _
  rw [e, gam.1, mul_one]
  refine ConvexityBound.bound (X1 s) (pole s) (by positivity) ?_ (by linarith) (by linarith) (norm_nonneg _) ((eul (1 - s) (by simp; linarith)).2 x hx) (norm_nonneg _) (gam.2 s u l) lt.2.le n1
  rw [pow_add]
  refine mul_le_mul ((pow_le_pow_right₀ (mod_cast Int.one_le_abs (discr_ne_zero F)) ((a12_ht.rankinSelberg_gd_and_rank_le hT h hf.1 hg.1 fR gR hη).2 LocalParameterResInd.pl)).trans
    (hN.le.trans (pow_le_pow_left₀ zero_le_two (X2 s) _))) (cd.trans (pow_le_pow_left₀ (by positivity) ?_ _)) Q0 (by positivity)
  nlinarith only [P1, norm_nonneg (s - 1)]

end ArtinSoluble.X.A12
