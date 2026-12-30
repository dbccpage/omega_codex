import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.ConditionPaths
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.RealStepChain
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.ImaginarySteps

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular

variable {r : ℕ}

open Finset Polynomial Complex ComplexConjugate in
theorem exists_turned_roots (r : ℕ) {θ : ℝ} (m : |θ| < Real.pi / 2) : ∃ (R : Roots) (a k : unitInterval → ℝ), Continuous a ∧ a 0 = θ ∧ a 1 = 0 ∧ k 0 = 1 ∧
    (∀ t, 0 < k t ∧ k t ≤ 1) ∧ ∀ t v, k t * (cexp (a t * I) * charge r (R.poly (4 * (r + 1)) t) v).re = (cexp (θ * I) * ideal r v).re := by
  have J0 : 0 < 4 * (r + 1) := by omega
  have even : (-1 : ℂ) ^ (4 * (r + 1)) = 1 := Even.neg_one_pow ⟨2 * (r + 1), by omega⟩
  unfold ideal; generalize 4 * (r + 1) = J at *
  have re0 : 0 < (cexp (θ * I)).re := by simpa using Real.cos_pos_of_mem_Ioo (abs_lt.1 m)
  have unit : ‖cexp (θ * I)‖ = 1 := by simp
  have arg0 : arg (cexp (θ * I)) = θ := by rw [exp_mul_I]; exact arg_cos_add_sin_mul_I (by obtain ⟨_, _⟩ := abs_lt.1 m; constructor <;> angles)
  generalize cexp (θ * I) = ζ at *
  have ζ0 := ne_zero_of_re_pos re0
  let c (t : unitInterval) : ℂ := (ζ + (t.1 ^ J : ℝ) * conj ζ) / (1 + t.1 ^ J : ℝ)
  have den (t : unitInterval) : 0 < 1 + t.1 ^ J := by have := t.2.1; positivity
  have cre (t) : 0 < (c t).re := by have := t.2.1; simp only [c, div_ofReal_re, add_re, re_ofReal_mul, conj_re]; positivity
  obtain ⟨ω, root, prod⟩ : ∃ ω : ℕ → ℂ, (∀ l, ω l ^ J = -(conj ζ / ζ)) ∧ ∀ x y, ζ * ∏ l ∈ range J, (x - ω l * y) = ζ * x ^ J + conj ζ * y ^ J := by
    obtain ⟨α, e⟩ := IsAlgClosed.exists_pow_nat_eq (-(conj ζ / ζ)) J0
    have p := isPrimitiveRoot_exp J J0.ne'
    generalize cexp _ = z at p
    refine ⟨fun l => z ^ l * α, fun l => by rw [mul_pow, pow_right_comm, p.pow_eq_one, e]; simp, fun x y => ?_⟩
    have := congrArg (eval x) (X_pow_sub_C_eq_prod p J0 (α := α * y) rfl)
    simp [eval_prod, mul_pow, e] at this
    simp only [mul_assoc, ← this]; field_simp
  have one (l) : normSq (ω l) = 1 := by rw [normSq_eq_norm_sq, (pow_eq_one_iff_of_nonneg (norm_nonneg (ω l)) J0.ne').1 (by simp [← _root_.norm_pow, root, unit]), one_pow]
  have ne (l) (t : unitInterval) {u : ℂ} (e : u ^ J = 1) : u - ω l * t ≠ 0 := fun z => ne_zero_of_re_pos (cre t) (div_eq_zero_iff.2 (.inl (by
    rw [sub_eq_zero.1 z, mul_pow, root] at e; field_simp at e; push_cast; linear_combination -e)))
  have ne₁ (l t) := ne l t (one_pow J)
  have ne₂ (l t) := ne l t even
  have im (l) (t : ℝ) : (I * (-1 - ω l * t) / (1 - ω l * t)).im = (t ^ 2 - 1) / normSq (1 - ω l * t) := by
    rw [div_im, ← sub_div]; congr 1
    have := one l; simp [normSq_apply] at this ⊢; linear_combination t ^ 2 * this
  let R : Roots := ⟨fun l t => I * (-1 - ω l * t) / (1 - ω l * t), fun l => .div₀ (by fun_prop) (by fun_prop) (ne₁ l), fun l t => by simp [ne₁, ne₂],
    fun l t => im l t ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_one₀ t.2.1 t.2.2)) (normSq_nonneg _), by simp, fun l => by rw [im]; simp⟩
  have c0 : c 0 = ζ := by simp [c, J0.ne']
  refine ⟨R, fun t => arg (c t), (‖c ·‖), continuousOn_arg.comp_continuous (.div₀ (by fun_prop) (by fun_prop) fun t => ofReal_ne_zero.2 (den t).ne') (.inl <| cre ·),
    by simpa only [c0], arg_eq_zero_iff.2 ⟨(cre 1).le, by simp only [c, div_ofReal_im]; simp⟩, by simpa only [c0],
    fun t => ⟨norm_pos_iff.2 (ne_zero_of_re_pos (cre t)), ?_⟩, fun t v => ?_⟩
  · simp only [c]; rw [norm_div, Complex.norm_of_nonneg (den t).le, div_le_one (den t)]; grw [norm_add_le]; simp [unit, abs_of_nonneg t.2.1]
  have e : C (ζ + (t.1 ^ J : ℝ) * conj ζ) * R.poly J t = C ζ * (X + C (-I)) ^ J + C ((t.1 ^ J : ℝ) : ℂ) * (C (conj ζ) * (X + C I) ^ J) := Polynomial.funext fun x => by
    simp only [Roots.poly, eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_prod]
    have k : (∏ l ∈ range J, (1 - ω l * t)) * ∏ l ∈ range J, (x + R.γ l t) = ∏ l ∈ range J, (x + -I - ω l * (t * (x + I))) :=
      prod_mul_distrib.symm.trans (prod_congr rfl fun l _ => by rw [mul_add, mul_div_cancel₀ _ (ne₁ l t)]; ring)
    replace k := congrArg (ζ * ·) k
    simp only [← mul_assoc ζ, prod, one_pow, mul_pow] at k; push_cast; linear_combination k
  rw [← re_ofReal_mul, ← mul_assoc, norm_mul_exp_arg_mul_I]
  simp only [centralCharge_apply, mul_sum, re_sum, ← mul_assoc, re_mul_ofReal]
  refine sum_congr rfl fun k _ => congrArg (· * _) ?_
  have d : ((X + C I) ^ J).coeff k = conj (((X + C (-I)) ^ J).coeff k) := by rw [coeff_X_add_C_pow, coeff_X_add_C_pow]; simp
  have := congrArg (fun p => (coeff p k).re) e
  simp only [coeff_add, coeff_C_mul, d, ← map_mul, add_re, re_ofReal_mul, conj_re] at this
  rw [div_mul_eq_mul_div, div_ofReal_re, this, div_eq_iff (den t).ne']; ring

open Real Set

theorem ideal_nondeg {θ : ℝ} (m : |θ| < π / 2) (v : Jet r) (d : der v = 0) (z : ((Complex.exp (θ * .I) • ideal r) v).re = 0) : v = 0 := by
  have h (k : Fin r) : v k.succ = 0 := by have := congrFun d k.castSucc; simp [der_apply] at this; exact this
  rw [_root_.smul_apply, ideal, centralCharge_apply, Fin.sum_univ_succ, Polynomial.coeff_X_add_C_pow] at z
  exact funext (Fin.cases (by simpa [h, pow_mul, Even.neg_pow (show Even 4 by decide), (cos_pos_of_mem_Ioo (abs_lt.1 m)).ne'] using z) h)

theorem exists_datum {K η} (n : Narrow r K η) {q : ℚ} (lt : η * q < 1) (C : ℝ) : ∃ d : Datum, d.η = η ∧ d.q = q ∧ ∀ (s : Setting r) (σ τ : Stability s.D) z,
    Good σ z K → IsStep σ τ η (q : ℝ) → (∀ X, σ.mass X ≤ C * τ.mass X) → d.IsDatumFor σ τ := by
  obtain ⟨a, b, a0, b0, eq⟩ : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℝ) = (1 - η * q) * b := by
    have p := Rat.num_pos.2 (sub_pos.2 lt); have e := Rat.mul_den_eq_num (1 - η * q)
    lift (1 - η * q).num to ℕ using p.le with a
    exact ⟨a, _, by omega, (1 - η * q).pos, mod_cast e.symm⟩
  have small := n.mem ⟨n.1.le, le_rfl⟩
  exact ⟨⟨η, q, a, b, max (speed r K) C, ⟨n.1, b0, le_max_of_le_left (speed_nonneg r K)⟩, eq⟩, rfl, rfl, fun s σ τ z g st le =>
    ⟨⟨⟨n.1, a0⟩, ⟨_, speed_nonneg r K, g.speed⟩, g.turns _ small, g.mass_twist small, fun θ X => by
      have x := congrArg Complex.re (st.Z X); have y := congrArg Complex.im (st.Z X)
      simp at x y; simp only [Stability.proj, eq]; linear_combination b * cos θ * x + b * sin θ * y, st.lower, st.upper⟩,
    fun a => g.turns a (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)), fun X => (le X).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by simp))⟩⟩

theorem exists_paths (R : Roots) (l : ℕ) : ∀ ε > 0, ∃ δ > 0, ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0,
    ∃ (w : Bool × unitInterval → CentralCharge r) (steps : _), Continuous w ∧ (∀ t, Admissible (w t) ∧ dist (w t) (charge r (R.poly l t.2)) < ε) ∧
      dist (fold steps (charge r 1)) (charge r (R.poly l 1)) < ε ∧ ∃ K' > 0, ∃ C ≥ 0, ∀ (s : Setting r) (σ : Stability s.D) i, Good σ (z i) K →
        ∃ τ, IsPath τ ∧ (∀ t, Good (τ t) (w (i, t)) K') ∧ Chain steps σ (τ 1) ∧ ImChain ξ σ (z i) l (τ 0) (w (i, 0)) ∧
          (∀ t X, (τ t).mass X ≤ C * σ.mass X ∧ σ.mass X ≤ C * (τ t).mass X) ∧
            ∀ k ≤ l, ∀ X, ‖charge r (R.poly k 0) (s.χ X)‖ ≤ 16 ^ l * (τ 0).mass X + ε * ‖s.χ X‖ := by
  have near {s : Setting r} {σ : Stability s.D} {z w K ε} (g : Good σ z K) (l : dist z w < ε) (X) : ‖w (s.χ X)‖ ≤ σ.mass X + ε * ‖s.χ X‖ :=
    (norm_le_insert' _ (z (s.χ X))).trans (add_le_add (g.Z X ▸ σ.norm_Z_le X) ((w - z).le_of_opNorm_le (dist_eq_norm' z w ▸ l.le) _))
  induction l with
  | zero =>
    exact fun ε pos => ⟨ε, pos, fun z d a K K0 _ _ => ⟨(z ·.1), [], by fun_prop, fun _ => ⟨a _, d _⟩, by simpa [fold, Roots.poly], K, K0, 1, zero_le_one, fun s σ i g =>
      ⟨fun _ => σ, fun _ _ p => .of_forall fun _ => (Turns.refl _).mono p.le, fun _ => g, rfl, ⟨rfl, rfl⟩, by simp, by simpa [Roots.poly] using near g (d i)⟩⟩⟩
  | succ l ih =>
  intro ε pos
  have cγ := R.continuous l
  obtain ⟨ε', pos', tube⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_univ (X := unitInterval)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ × CentralCharge r))
    (P := fun x t => dist (step x.1 (R.γ l t + (t * x.2.1 : ℝ)) (charge r (R.poly l t) + x.2.2)) (charge r (R.poly (l + 1) t)) < ε ∧
      R.γ l t + (t * x.2.1 : ℝ) ≠ 0 ∧ x.1 * ((R.γ l 1).re + x.2.1) < 1) fun t _ =>
    (((continuous_step (by fun_prop) (by fun_prop) ((R.continuous_centralCharge l).snd'.add continuous_fst.snd.snd)).dist
      (R.continuous_centralCharge _).snd').continuousAt.eventually_lt_const (by simpa [R.succ])).and <|
        (ContinuousAt.eventually_ne (by fun_prop) (by simpa using R.ne l t)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  obtain ⟨δ, δ0, ih⟩ := ih (min ε ε') (lt_min pos pos')
  refine ⟨δ, δ0, fun z d a K K0 ξ ξ0 => ?_⟩
  obtain ⟨w, steps, cw, hw, hs, K₁, K0, C₁, C0, ih⟩ := ih z d a K K0 ξ ξ0
  obtain ⟨η, n, small⟩ := exists_narrow r K₁ (lt_min pos' ξ0)
  obtain ⟨small, small'⟩ := lt_min_iff.1 small
  obtain ⟨q, close⟩ := exists_rat_near (R.γ l 1).re pos'
  obtain ⟨γ, cγ, γ0, γ1, im, hγ⟩ : ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = -.I ∧ γ 1 = (q : ℝ) ∧ (∀ t, (γ t).im ≤ 0) ∧
      ∀ t u, dist u (charge r (R.poly l t)) < min ε ε' → dist (step η (γ t) u) (charge r (R.poly (l + 1) t)) < ε ∧ γ t ≠ 0 ∧ (η * q : ℝ) < 1 :=
    ⟨fun t => R.γ l t + (t * (q - (R.γ l 1).re) : ℝ), by fun_prop, by simp [R.zero], Complex.ext (by simp) (by simp [R.one]), by simp [R.im], fun t u hu => by
      simpa only [add_sub_cancel] using tube (y := (η, q - (R.γ l 1).re, u - charge r (R.poly l t))) (by
        rw [dist_zero_right]
        exact max_lt ((abs_of_pos (Rat.cast_pos.2 n.1)).trans_lt small) (max_lt ((abs_sub_comm ..).trans_lt close)
          ((dist_eq_norm ..).symm.trans_lt (lt_min_iff.1 hu).2))) t trivial⟩
  have hs := (hγ 1 _ hs).1
  replace hγ (i t) := hγ t _ (hw (i, t)).2
  obtain ⟨g, g0, lo⟩ := isCompact_univ.exists_forall_le' (f := fun t => ‖γ t‖ ^ 2) (a := 0) (by fun_prop) fun t _ => by have := (hγ true t).2.1; positivity
  obtain ⟨G, G0, hi⟩ := (isCompact_range cγ).isBounded.exists_pos_norm_le
  obtain ⟨K₂, K2, C₃, C3, μ, φ, lt, next⟩ := exists_step (isCompact_range cw) (forall_mem_range.2 fun t => (hw t).1) n K0 g0 G0
  obtain ⟨D, eη, eq, is⟩ := exists_datum n (q := q) (mod_cast (hγ true 1).2.2) C₃
  refine ⟨_, D :: steps, continuous_step continuous_const cγ.snd' cw, fun t => ⟨(hw t).1.step η (hγ true _).2.1 (im _), (hγ t.1 t.2).1⟩, by subst eη eq; rw [γ1] at hs; exact hs,
    K₂, K2, C₁ * C₃, by positivity, fun s σ i good => ?_⟩
  obtain ⟨τ, path, good, chain, flat, mass, sep⟩ := ih s σ i good
  choose ρ good' st off mass' using fun t => next s (τ t) _ ⟨(i, t), rfl⟩ (good t) (γ t) (lo t trivial) (hi _ ⟨t, rfl⟩) (im t)
  refine ⟨ρ, fun t ζ ζ0 => ?_, good', ⟨_, chain, is s _ _ _ (good 1) (γ1 ▸ st 1) fun X => (mass' 1 X).2.1⟩,
    ⟨_, _, η, flat, γ0 ▸ st 0, (abs_of_pos (Rat.cast_pos.2 n.1)).trans_lt small', by rw [← γ0], (good' 0).Z⟩,
    fun t X => ⟨by grw [(mass' t X).1, (mass t X).1]; linarith, by grw [(mass t X).2, (mass' t X).2.1]; linarith⟩, fun k le X => ?_⟩
  · have b : max (φ + π / 2) 0 < π := max_lt (by angles) pi_pos
    have c₁ : Tendsto (fun u => |centre μ (γ t) - centre μ (γ u)|) (𝓝 t) (𝓝 0) := Continuous.tendsto' (by unfold centre; fun_prop) _ _ (by simp)
    have c₂ : Tendsto (fun u => ‖step η (γ t) (w (i, t)) - step η (γ u) (w (i, u))‖ * K₂) (𝓝 t) (𝓝 0) :=
      ((continuous_const.sub (continuous_step continuous_const cγ (cw.comp (.prodMk_right i)))).norm.mul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [path t ((π / 2 - φ) / 2) (by angles), c₁.eventually_le_const (u := (π / 2 - φ) / 2) (by angles), c₂.eventually_le_const (half_pos ζ0),
      c₂.eventually_lt_const (Stability.rigidBound_pos (le_max_right ..) b)] with u turns _ _ k
    exact (Stability.rigid (((off t).turns (off u) turns).mono (le_max_of_le_left (by angles))) (fun X => by
      rw [(good' t).Z, (good' u).Z, mul_assoc]
      exact (step η (γ t) (w (i, t)) - step η (γ u) (w (i, u))).le_opNorm_of_le ((good' t).bound X)) b (by positivity) k).mono
  obtain le | rfl := Nat.of_le_succ le
  · have : (τ 0).mass X ≤ 16 * (ρ 0).mass X := by simpa [γ0] using (mass' 0 X).2.2
    grw [sep k le, this, min_le_left, pow_succ, mul_assoc]
  · exact (near (good' 0) (hγ i 0).1 X).trans (add_le_add (le_mul_of_one_le_left (by simp) (one_le_pow₀ (by simp))) le_rfl)

end FormsAsCovers.Hall.Angles.Ordinary
