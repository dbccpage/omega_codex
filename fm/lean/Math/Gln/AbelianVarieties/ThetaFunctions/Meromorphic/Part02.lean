import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Meromorphic.DivisionBound
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.Siegel

namespace TorusMeromorphicFunctions.B.G

open Filter Topology Metric MvPolynomial Asymptotics
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem eq_zero_of_high_order_vanishing {A : Finset E} {r : E → ℝ} {q : E → E → ℂ} {T : Set E} (r0 : ∀ a, 0 < r a)
    (an : ∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (q a) w ∧ ∃ᶠ z in 𝓝 w, q a z ≠ 0)
    (cov : ∀ z, ∃ l ∈ T, ∃ a ∈ A, z + l ∈ ball a (r a)) :
    ∃ L : ℕ, ∀ (D : ℕ) (H : E → ℂ) (G : E → E → ℂ), (∀ l ∈ T, ∀ w, H (w + l) = H w) →
      (∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (G a) w ∧ (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ a ∈ A, (fun y => G a (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ (L * D + 1)) →
        ∀ a ∈ A, ∀ w ∈ closedBall a (r a), G a w = 0 := by
  have := FiniteDimensional.proper ℂ E
  have s₁ (a) : closedBall a (r a) ⊆ closedBall a (3 * r a) :=
    closedBall_subset_closedBall (by linarith [r0 a])
  have s₂ (a) : closedBall a (2 * r a) ⊆ ball a (3 * r a) := closedBall_subset_ball (by linarith [r0 a])
  have key : ∀ a ∈ A, ∀ᶠ δ : ℝ in 𝓝 0, ∀ w ∈ closedBall a (2 * r a), 0 ≤ δ → ∀ (D : ℕ) (H : E → ℂ)
      (G : E → E → ℂ) (m : ℝ), (∀ l ∈ T, ∀ w, H (w + l) = H w) → (∀ a, ∀ w ∈ closedBall a (3 * r a),
        AnalyticAt ℂ (G a) w ∧ (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ m) → δ ^ D * ‖G a w‖ ≤ m := fun a _ => by
    refine (isCompact_closedBall a _).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨l, t, b, m, o⟩ := cov w
    obtain ⟨a₁, a₂⟩ := an a w (ball_subset_closedBall (s₂ a hw))
    obtain ⟨b₁, b₂⟩ := an b _ (s₁ b (ball_subset_closedBall o))
    have tl : AnalyticAt ℂ (· + l) w := analyticAt_id.add analyticAt_const
    have b₃ : AnalyticAt ℂ (fun z => q b (z + l)) w := b₁.comp (f := (· + l)) tl
    have b₄ : ∃ᶠ z in 𝓝 w, q b (z + l) ≠ 0 := by
      rwa [← map_add_right_nhds, frequently_map] at b₂
    obtain ⟨c, c₁, c₂⟩ : ∃ c : ℂ, ‖c * q a w ^ 2‖ < 1 ∧ c ≠ 0 :=
      ((((continuous_mul_const _).norm.tendsto' 0 0 (by simp)).eventually_lt_const one_pos).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    obtain ⟨δ, d₀, d⟩ := div_bd (analyticAt_const.mul (a₁.mul b₃))
      ((frequently_mul_ne_zero_of_analyticAt a₁ b₃ a₂ b₄).mono fun z h => mul_ne_zero c₂ h)
      (U := {z | z ∈ ball a (3 * r a) ∧ z + l ∈ ball b (r b) ∧ ‖c * q a z ^ 2‖ < 1})
      (Eventually.and (isOpen_ball.mem_nhds (s₂ a hw)) ((tl.continuousAt.eventually (isOpen_ball.mem_nhds o)).and
        (((a₁.continuousAt.tendsto.pow 2).const_mul c).norm.eventually_lt_const c₁)))
    rw [nhds_prod_eq]
    refine ((eventually_le_nhds d₀).prod_mk d).mono fun x h x₀ D H G n p g k => ?_
    refine le_trans (by gcongr; exact h.1) (h.2 (G a) D n
      (fun z u => (g a z (ball_subset_closedBall u.1)).1) fun z u y => ?_)
    have y' := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 y).2
    have e := k b m _ (ball_subset_closedBall u.2.1)
    rw [(g b _ (s₁ b (ball_subset_closedBall u.2.1))).2 y'.2, p l t] at e
    rw [(g a z (ball_subset_closedBall u.1)).2 y'.1]
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (n := D) (norm_nonneg _) u.2.2.le)).trans e)
    simp only [Pi.mul_apply, norm_mul, norm_pow]
    ring
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually ((eventually_all_finset A).2 key)).exists
  refine ⟨L, fun D H G p g o b hb => ?_⟩
  choose z z₁ z₂ using fun a => (isCompact_closedBall a (r a)).exists_isMaxOn (f := fun w => ‖G a w‖)
    (nonempty_closedBall.2 (r0 a).le) fun w h => (g a w (s₁ a h)).1.continuousAt.norm.continuousWithinAt
  obtain ⟨a, ha, mx⟩ := A.exists_max_image (fun a => ‖G a (z a)‖) ⟨b, hb⟩
  have bd : ∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ ‖G a (z a)‖ := fun b m w h =>
    le_trans (z₂ b h) (mx b m)
  have H' : G a =O[𝓝 a] fun w => ‖w - a‖ ^ (L * D + 1) := by
    have := (o a ha).comp_tendsto (k := fun w => w - a) (l' := 𝓝 a)
      (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g0 : G a a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := G a) (R₁ := 2 * r a)
    (R₂ := ‖G a (z a)‖ / (1 / 2) ^ (L * D)) (n := L * D)
    (fun w hw => (g a w (ball_subset_closedBall (s₂ a (ball_subset_closedBall
      hw)))).1.differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [g0, mem_closedBall_zero_iff, le_div_iff₀' (by positivity), pow_mul]
      exact hL a ha w (ball_subset_closedBall hw) (by positivity) D H G _ p g bd)
    (by
      simp only [g0, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow (L * D).lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (closedBall_subset_ball (by linarith [r0 a]) (z₁ a))
  have d : dist (z a) a / (2 * r a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith [r0 a])]
    linarith [mem_closedBall.1 (z₁ a)]
  have := r0 a
  rw [g0, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at S
  exact fun w h => norm_le_zero_iff.1 (by linarith [bd b hb w h])

theorem sieg {κ : Type} [Fintype κ] (c : Module.finrank ℂ E < Fintype.card κ) {F : E → κ → ℂ}
    (h : ∀ j, IsLocallyAnalyticQuotient (F · j)) {K : Set E} (k : IsCompact K) (p : ∀ z, ∃ l, z + l ∈ K ∧ ∀ w, F (w + l) = F w) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧ ∀ z, ContinuousAt F z → eval (F z) P = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  choose s q s₁ q₁ q₂ e using exists_common_analytic_denominator h
  choose r' r0 hr using fun a => nhds_basis_closedBall.eventually_iff.1
    (((q₁ a).eventually_analyticAt.and (eventually_frequently_ne_zero_of_analyticAt (q₁ a) (q₂ a))).and ((s₁ a).eventually_analyticAt.and (e a)))
  obtain ⟨r, rfl⟩ : ∃ r : E → ℝ, r' = fun a => 3 * r a := ⟨fun a => r' a / 3, funext fun a => by ring⟩
  replace r0 (a) : 0 < r a := by linarith [r0 a]
  obtain ⟨A, -, hA⟩ := k.elim_nhds_subcover (fun a => ball a (r a)) fun a _ => ball_mem_nhds a (r0 a)
  have cov (z) : ∃ l ∈ {l | ∀ w, F (w + l) = F w}, ∃ a ∈ A, z + l ∈ ball a (r a) :=
    (p z).imp fun l t => ⟨t.2, by simpa using hA t.1⟩
  obtain ⟨L, H⟩ := eq_zero_of_high_order_vanishing r0 (fun a w m => (hr a m).1) cov
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card κ = d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, A.card * (L * d + 1) ^ Module.finrank ℂ E = n := ⟨_, rfl⟩
  let g : E → (κ → Fin (n + 1)) → E → ℂ := fun a β z => ∏ j, q a z ^ (n - β j) * s a z j ^ (β j).1
  have ga (a β) (w) (m : w ∈ closedBall a (3 * r a)) : AnalyticAt ℂ (g a β) w :=
    Finset.analyticAt_fun_prod _ fun j _ => ((hr a m).1.1.pow _).mul
      ((analyticAt_pi_iff.1 (hr a m).2.1 j).pow _)
  choose D hD using fun a => AnalyticThetaSeries.K.InSiegelHalfSpace₂.taylor (g a) (a := a)
    (fun β => ga a β a (mem_closedBall_self (by linarith [r0 a]))) (L * (n * d) + 1)
  let T : Matrix (A × (Fin (Module.finrank ℂ E) → Fin (L * (n * d) + 1))) (κ → Fin (n + 1)) ℂ :=
    fun x β => D x.1 x.2 β
  obtain ⟨y, y₁, y₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((L * d + 1) * (n + 1)) ^ Module.finrank ℂ E := by
            gcongr
            nlinarith [Nat.zero_le (L * d), Nat.zero_le n]
        _ = n * (n + 1) ^ Module.finrank ℂ E := by rw [mul_pow, ← mul_assoc, hn]
        _ < (n + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_right n.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right n.succ_pos c))
  let x : (κ → Fin (n + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have xi : Function.Injective x := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (x β) (y β), fun z => y₀ (funext fun β => ?_), fun z hz => ?_⟩
  · simpa [coeff_sum, coeff_monomial, xi.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (x β)) z
  generalize hP : ∑ β, monomial (x β) (y β) = P
  have v (a w) (m : w ∈ closedBall a (3 * r a)) (o : q a w ≠ 0) :
      ∑ β, y β * g a β w = q a w ^ (n * d) * eval (F w) P := by
    simp only [← hP, map_sum, eval_monomial, Finset.mul_sum, g, (hr a m).2.2 o]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, Finsupp.prod_fintype _ _ (by simp), pow_mul, ← hd, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (β j).2)]
    rfl
  have z₀ := H (n * d) (fun w => eval (F w) P) (fun a w => ∑ β, y β * g a β w)
    (fun l t w => by rw [t w]) (fun a w m => ⟨Finset.analyticAt_fun_sum _ fun β _ =>
      analyticAt_const.mul (ga a β w m), v a w m⟩) fun a m => hD a y fun α =>
        (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
          (congrFun (LinearMap.mem_ker.1 y₁) (⟨a, m⟩, α))
  obtain ⟨l, t, a, m, o⟩ := cov z
  have sb : ball a (r a) ⊆ closedBall a (3 * r a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [r0 a]))
  have f := (hr a (sb o)).1.2.and_eventually (isOpen_ball.mem_nhds o)
  rw [← map_add_right_nhds, frequently_map] at f
  by_contra b
  obtain ⟨w, ⟨w₁, w₂⟩, w₃⟩ := (f.and_eventually
    ((P.continuous_eval.continuousAt.comp hz).eventually_ne b)).exists
  have := (v a _ (sb w₂) w₁).symm.trans (z₀ a m _ (ball_subset_closedBall w₂))
  rw [t w] at this
  exact mul_ne_zero (pow_ne_zero _ w₁) w₃ this

end TorusMeromorphicFunctions.B.G
