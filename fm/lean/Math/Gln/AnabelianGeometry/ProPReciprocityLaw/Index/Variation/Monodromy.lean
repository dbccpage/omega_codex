import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Algebraic
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Liouville

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Filter Topology Set Polynomial Metric

variable {K M : Type} [Field K] [Algebra K ℂ] [TopologicalSpace M] {p f : M → ℂ} {Z : Finset ℂ} {z : ℂ}
  {x : M} {σ : ℂ ≃+* ℂ} {Q : K[X][X]}

theorem exists_polynomial_of_growth {q : ℂ → ℂ} {c : ℝ} {n : ℕ} (hq : ∀ z ∉ Z, DifferentiableAt ℂ q z)
    (hb : ∀ z, ‖q z‖ ≤ c * max 1 ‖z‖ ^ n) : ∃ P : ℂ[X], ∀ z ∉ Z, q z = P.eval z := by
  have e (z) (hz : z ∉ Z) : limUnder (𝓝[≠] z) q = q z := (hq z hz).continuousAt.continuousWithinAt.limUnder_eq
  have d : Differentiable ℂ fun z => limUnder (𝓝[≠] z) q := fun z => by
    have a : ∀ᶠ w in 𝓝 z, w ≠ z → w ∉ Z :=
      eventually_nhdsWithin_iff.1 (nhdsNE_le_cofinite z Z.eventually_cofinite_notMem)
    have b := ((by fun_prop : Continuous fun w : ℂ => c * max 1 ‖w‖ ^ n).tendsto z).eventually_le_const (lt_add_one _)
    refine ((Complex.differentiableOn_update_limUnder_of_bddAbove (a.and b)
      (fun w h => (hq w (h.1.1 h.2)).differentiableWithinAt)
      ⟨_, forall_mem_image.2 fun w h => (hb w).trans h.1.2⟩).differentiableAt (a.and b)).congr_of_eventuallyEq
      (a.mono fun w h => ?_)
    by_cases k : w = z
    · simp [k]
    · simp [k, e w (h k)]
  obtain ⟨P, -, hP⟩ := Forms.Transfer.Analytic.Liouville.exists_polynomial (N := n + 1) d (by
    refine squeeze_zero_norm' ?_ (tendsto_norm_cobounded_atTop.const_div_atTop c)
    filter_upwards [Bornology.le_cofinite ℂ Z.eventually_cofinite_notMem, eventually_cobounded_le_norm 1] with z hz h
    grw [e z hz, norm_div, hb z]
    rw [max_eq_right h, norm_pow, pow_succ', mul_div_mul_right _ _ (by positivity)])
  exact ⟨P, fun z hz => (e z hz).symm.trans (hP z)⟩

theorem apply_eval_of_natCast {P : ℂ[X]} (h : ∀ n : ℕ, ↑n ∉ Z → σ (P.eval ↑n) = P.eval ↑n) (z : ℂ) :
    σ (P.eval z) = P.eval (σ z) := by
  have e (z) : (P.map σ.toRingHom).eval (σ z) = σ (P.eval z) := eval_map_apply σ.toRingHom z
  rw [← e, eq_of_infinite_eval_eq (P.map σ.toRingHom) P]
  refine ((infinite_range_of_injective Nat.cast_injective).sdiff Z.finite_toSet).mono ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  simpa only [map_natCast] using! (e n).trans (h n hn)

theorem exists_norm_coeff_le (Q : K[X][X]) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n : ℕ, ∀ (z : ℂ) i, ‖aeval z (Q.coeff i)‖ ≤ c * max 1 ‖z‖ ^ n := by
  have key (r : K[X]) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖aeval z r‖ ≤ n * max 1 ‖z‖ ^ n := by
    filter_upwards [eventually_ge_atTop r.natDegree, tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (∑ i ∈ Finset.range (r.natDegree + 1), ‖algebraMap K ℂ (r.coeff i)‖)] with n h k z
    grw [← k, Finset.sum_mul, aeval_def, eval₂_eq_sum_range]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 _) i).trans
      (pow_le_pow_right₀ (le_max_left ..) ((Finset.mem_range_succ_iff.1 hi).trans h))) (norm_nonneg _)
  obtain ⟨n, h, k⟩ := ((eventually_ge_atTop 1).and (Q.finite_range_coeff.eventually_all.2 fun r _ => key r)).exists
  exact ⟨n, mod_cast h, n, fun z i => k _ ⟨i, rfl⟩ z⟩

theorem mem_roots_equationAt (h : aeval z Q.leadingCoeff ≠ 0) {a} :
    a ∈ (equationAt Q z).roots ↔ (equationAt Q z).eval a = 0 :=
  mem_roots fun k => h (by simpa [equationAt] using congrArg (coeff · Q.natDegree) k)

namespace IsUnbranched
variable [T2Space M] (hp : IsUnbranched Z p)
include hp

theorem differentiableAt_prod (hf : IsHolomorphic p f) (hz : z ∉ Z) (hQ : ∀ x, (equationAt Q (p x)).eval (f x) = 0)
    (hQ' : ∀ x, p x = z → (equationAt Q (p x)).derivative.eval (f x) ≠ 0) {V : ℂ → Finset ℂ}
    (hV : ∀ᶠ w in 𝓝 z, ∀ b, b ∈ V w ↔ ∃ x, p x = w ∧ f x = b) [Nonempty M] (a : K[X]) (τ : ℂ) :
    DifferentiableAt ℂ (fun w => ∏ b ∈ V w, aeval w a * (τ - b)) z := by
  obtain ⟨r, hr, S, hS, cov⟩ := hp.exists_sheets hz
  choose! c hc e using fun b => (hV.self_of_nhds b).1
  have h0 : z ∈ ball z r := mem_ball_self hr
  have an (x hx) := hf.analyticOnNhd (hS x hx).1
  have uniq (x) (hx : p x = z) (y) (hy : p y = z) (h : f y = f x) :
      EqOn (fun w => f (S y w)) (fun w => f (S x w)) (ball z r) := by
    obtain ⟨F, -, hF⟩ := exists_branch (hQ x) (hQ' x hx)
    have key (y) (hy : p y = z) (h : f y = f x) : F =ᶠ[𝓝 z] fun w => f (S y w) := by
      have t := (an y hy z h0).continuousAt.tendsto
      rw [(hS y hy).2, h] at t
      filter_upwards [(tendsto_id.prodMk_nhds t).eventually (hx ▸ hF), ball_mem_nhds z hr] with w k hw
      exact k.1 (by simpa [(hS y hy).1.2 w hw] using hQ (S y w))
    exact (an y hy).eqOn_of_preconnected_of_eventuallyEq (an x hx) (convex_ball z r).isPreconnected h0
      ((key y hy h).symm.trans (key x hx rfl))
  have : AnalyticAt ℂ (fun w => ∏ b ∈ V z, aeval w a * (τ - f (S (c b) w))) z := Finset.analyticAt_fun_prod _
    fun b hb => (analyticAt_id.aeval_polynomial a).mul (analyticAt_const.sub (an _ (hc b hb) z h0))
  refine (this.congr ?_).differentiableAt
  filter_upwards [hV, ball_mem_nhds z hr, eventually_injOn (fun b hb => (an _ (hc b hb) z h0).continuousAt)
    fun b hb => by rw [(hS _ (hc b hb)).2, e b hb]] with w mem hw inj
  refine Finset.prod_nbij _ (fun b hb => (mem _).2 ⟨_, (hS _ (hc b hb)).1.2 w hw, rfl⟩) inj
    (fun b hb => ?_) fun _ _ => rfl
  obtain ⟨y, rfl, rfl⟩ := (mem b).1 hb
  obtain ⟨x, hx, k⟩ := cov y hw
  have hb := (hV.self_of_nhds _).2 ⟨x, hx, rfl⟩
  exact ⟨f x, hb, (uniq x hx _ (hc _ hb) (e _ hb) hw).trans (congrArg f k)⟩

variable [Countable K] [CharZero K] [ConnectedSpace M] (hx : Transcendental K (p x))
  (hσ : ∀ c, IsAlgebraic K c → σ c = c) (hσx : σ (p x) = p x)
include hx hσ hσx

theorem exists_eq_conjugate (hf : f ∈ algebraicFunctions K p) : ∃ y, p y = p x ∧ f y = σ (f x) := by
  classical
  obtain ⟨Q, h0, hQ, r, hr, hQ'⟩ := hp.exists_simple_equation hf
  have hl := leadingCoeff_ne_zero.2 h0
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ z, z ∉ S ↔ z ∉ Z ∧ aeval z r ≠ 0 ∧ aeval z Q.leadingCoeff ≠ 0 :=
    ⟨Z ∪ (r.aroots ℂ).toFinset ∪ (Q.leadingCoeff.aroots ℂ).toFinset, by simp [hr, hl]⟩
  have hxS := (hS _).2 ⟨hp.notMem x, fun h => hx ⟨_, hr, h⟩, fun h => hx ⟨_, hl, h⟩⟩
  let V (z) := {b ∈ (equationAt Q z).roots.toFinset | ∃ y, p y = z ∧ f y = b}
  have hV (z) (hz : z ∉ S) (b) : b ∈ V z ↔ ∃ y, p y = z ∧ f y = b := by
    refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
    rintro ⟨y, rfl, rfl⟩
    exact Multiset.mem_toFinset.2 ((mem_roots_equationAt ((hS _).1 hz).2.2).2 (hQ y))
  let q (τ z : ℂ) := ∏ b ∈ V z, aeval z Q.leadingCoeff * (τ - b)
  obtain ⟨c, hc, n, hn⟩ := exists_norm_coeff_le Q
  have bound (τ z) : ‖q τ z‖ ≤ ((‖τ‖ + 2) * c) ^ Q.natDegree * max 1 ‖z‖ ^ (n * Q.natDegree) := by
    have h1 : 1 ≤ (‖τ‖ + 2) * (c * max 1 ‖z‖ ^ n) := one_le_mul_of_one_le_of_one_le
      (by linarith [norm_nonneg τ]) (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_max_left ..)))
    rw [pow_mul, ← mul_pow, mul_assoc, norm_prod]
    refine le_trans ?_ (pow_le_pow_right₀ (m := (V z).card) h1
      ((Finset.card_filter_le ..).trans (card_roots_equationAt Q z)))
    rw [← Finset.prod_const]
    gcongr with b hb
    by_cases h : aeval z Q.leadingCoeff = 0
    · simpa [h] using zero_le_one.trans h1
    have := norm_leadingCoeff_mul_le (B := c * max 1 ‖z‖ ^ n) (fun i => by simpa [equationAt] using hn z i)
      (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hb).1)
    rw [equationAt, leadingCoeff_map_of_leadingCoeff_ne_zero _ h] at this
    rw [mul_sub, add_mul, mul_comm _ τ]
    exact norm_sub_le_of_le (norm_mul_le_of_le le_rfl (hn z _)) this
  have fix (τ : ℕ) : σ (q τ (p x)) = q τ (p x) := by
    obtain ⟨P, hP⟩ := exists_polynomial_of_growth (Z := S) (q := q τ) (fun z hz =>
      hp.differentiableAt_prod hf.1 ((hS z).1 hz).1 hQ (fun y e h => ((hS z).1 hz).2.1 (e ▸ hQ' y h))
        ((S.finite_toSet.isClosed.isOpen_compl.eventually_mem hz).mono hV) _ _) (bound τ)
    rw [hP _ hxS, apply_eval_of_natCast (Z := S) fun k hk => ?_, hσx]
    rw [← hP _ hk]
    refine hσ _ (isAlgebraic_of_mem_closureAt (isAlgebraic_natCast k) (prod_mem fun b hb => ?_))
    obtain ⟨y, e, rfl⟩ := (hV _ hk b).1 hb
    exact mul_mem (aeval_mem_closureAt _) (sub_mem (natCast_mem _ τ) (e ▸ hf.2 y))
  obtain ⟨P, hP⟩ : ∃ P : ℂ[X], ∀ τ, P.eval τ = q τ (p x) :=
    ⟨∏ b ∈ V (p x), C (aeval (p x) Q.leadingCoeff) * (X - C b), by simp [q, eval_prod]⟩
  have root (τ) : P.eval τ = 0 ↔ τ ∈ V (p x) := by
    simp [hP, q, Finset.prod_eq_zero_iff, ((hS _).1 hxS).2.2, sub_eq_zero]
  rw [← hV _ hxS, ← root, ← apply_eval_of_natCast (Z := ∅) fun τ _ => by rw [hP, fix],
    (root _).2 ((hV _ hxS _).2 ⟨x, rfl, rfl⟩), map_zero]

theorem exists_forall_eq_conjugate {J : Type} [Fintype J] {f : J → M → ℂ}
    (hf : ∀ j, f j ∈ algebraicFunctions K p) : ∃ y, p y = p x ∧ ∀ j, f j y = σ (f j x) := by
  classical
  choose Q h0 hQ using fun j => hp.exists_equation (hf j)
  let T := (fun y j => f j y) '' {y | p y = p x}
  have : Finite T := (Set.Finite.pi' fun j => (equationAt (Q j) (p x)).roots.finite_toSet).subset <| by
    rintro _ ⟨y, e, rfl⟩ j
    exact (mem_roots_equationAt fun h => hx ⟨_, leadingCoeff_ne_zero.2 (h0 j), h⟩).2 (e.out ▸ hQ j y)
  obtain ⟨⟨_, y, e, rfl⟩, h⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun v : T => LinearMap.ker (Fintype.linearCombination K fun j => v.1 j - σ (f j x)))
    (iUnion_eq_univ_iff.2 fun a => by
      obtain ⟨y, e, h⟩ := hp.exists_eq_conjugate hx hσ hσx (f := ∑ j, a j • f j)
        (sum_mem fun j _ => Subalgebra.smul_mem _ (hf j) _)
      refine ⟨⟨_, y, e, rfl⟩, ?_⟩
      simpa [Fintype.linearCombination_apply, Algebra.smul_def, mul_sub, sub_eq_zero,
        hσ _ (isAlgebraic_algebraMap _)] using h)
  exact ⟨y, e, fun j => by simpa [sub_eq_zero] using Submodule.eq_top_iff'.1 h (Pi.single j 1)⟩

end IsUnbranched

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
