import Gln.GaussianModel.AllRanks.Chart.Heights
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.GaussianLaws
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.LatticePackingSums
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

noncomputable section

namespace Grand.HodgeSignConclusion

open MeasureTheory Matrix Real Tube Entry Limit

open BallForms (gauss)

variable {n j : ℕ} {N : Window} {q : Matrix (Fin n) (Fin n) ℝ} {f : Euc (Fin n) → ℝ} {K σ w R a : ℝ}

def bellMass (q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∫ v, exp (-π * ‖v‖ ^ 2) ∂gauss q

theorem bellMass_nonneg : 0 ≤ bellMass q := integral_nonneg fun _ => (exp_pos _).le

theorem abs_bell_le (x : ℝ) : |exp (-π * x ^ 2)| ≤ 1 := by rw [abs_exp, exp_le_one_iff, neg_mul, neg_nonpos]; positivity

theorem bellMass_le (h : q.PosSemidef) : (1 + √q.trace) * bellMass q ≤ 1 + √n := by
  rw [add_mul, one_mul]
  refine add_le_add ((le_abs_self _).trans (by simpa [bellMass] using norm_integral_le_of_norm_le_const (μ := gauss q) (f := fun v => exp (-π * ‖v‖ ^ 2)) (.of_forall fun v => abs_bell_le ‖v‖))) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨i, l⟩ := exists_trace_le hn q
  have := bellMass_nonneg (q := q)
  grw [l, sqrt_mul n.cast_nonneg, mul_assoc]
  refine mul_le_of_le_one_right (sqrt_nonneg _) ?_
  rcases (sqrt_nonneg (q i i)).eq_or_lt' with z | p
  · simp [z]
  have e := integral_inner_gauss h (EuclideanSpace.single i 1) (f := fun x => exp (-π * x ^ 2)) (by fun_prop)
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by positivity)] at e
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (e.le.trans (integral_mono_of_nonneg (.of_forall fun x => ?_)
    (integrable_exp_neg_mul_sq (b := π * √(q i i) ^ 2) (by positivity)) (.of_forall fun x => ?_)))) p.le).trans ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) (integrable_of_abs_le (by fun_prop) fun _ => abs_bell_le _) (.of_forall fun v => ?_)
    exact exp_le_exp.2 (mul_le_mul_of_nonpos_left (sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (by simp))) (neg_nonpos.2 pi_nonneg))
  · exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg ..) (exp_pos _).le
  · refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans_eq (by simp [mul_pow, mul_assoc])
    rw [ProbabilityTheory.gaussianPDFReal, coe_toNNReal _ (by positivity), mul_inv_cancel₀ (by positivity), sqrt_one, inv_one, one_mul, exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  · rw [integral_gaussian, div_mul_cancel_left₀ pi_ne_zero, sqrt_inv, sqrt_sq p.le, mul_inv_cancel₀ p.ne']

theorem atom_le (g : Matrix (Fin n) (Fin j) ℝ) (p) (h : q.PosSemidef) (t) (hf : Continuous f) (hσ : 0 < σ) (l : ∀ u, |f u| ≤ K * exp (-π * (‖u‖ / σ) ^ 2)) :
    |exp (-π * quad p t / σ ^ 2) * ∫ v, f (.toLp 2 (g *ᵥ t) + v) ∂gauss (σ ^ 2 • q)| ≤ K * exp (-π * quad (form g p q) t / σ ^ 2) * bellMass q := by
  obtain ⟨ξ, a, b⟩ := exists_quad_form g p h t
  have e := integral_gauss_add h (f := fun v => f (.toLp 2 ξ + σ • v)) (by fun_prop) (σ⁻¹ • ξ)
  have s (v : Euc (Fin n)) : .toLp 2 (g *ᵥ t) + σ • v = .toLp 2 ξ + σ • (v + .toLp 2 (q *ᵥ (σ⁻¹ • ξ))) := by
    rw [a, mulVec_smul, WithLp.toLp_smul, smul_add, smul_inv_smul₀ hσ.ne', WithLp.toLp_add]; abel
  rw [integral_gauss_smul h (f := fun v => f (WithLp.toLp 2 (g *ᵥ t) + v)) (by fun_prop)]
  simp only [s, e, bellMass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ) ((integrable_of_abs_le (by fun_prop) fun _ => abs_bell_le _).const_mul _) (.of_forall fun v => ?_)
  grw [norm_eq_abs, abs_mul, abs_mul, abs_exp, abs_exp, l]
  simp only [mul_left_comm _ K, mul_assoc K, ← exp_add]
  refine le_of_eq (congrArg (K * exp ·) ?_)
  rw [b]
  simp only [div_pow, norm_sq_eq_dot, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_smul,
    smul_eq_mul, quad, dotProduct_comm v.ofLp ξ]
  field_simp; ring

theorem pow_le_exp (k : ℕ) {x : ℝ} (h : 0 ≤ x) : (1 + x) ^ k * exp (-(x ^ 2)) ≤ exp (k ^ 2) := by
  grw [add_comm, add_one_le_exp x, ← exp_nat_mul, ← exp_add]
  exact exp_le_exp.2 (by nlinarith [sq_nonneg (x - k)])

theorem m_bell_le (F : BallForms n j) (t) (k : ℕ) (hw : 1 ≤ w) :
    (1 + √(quad F.Q t)) ^ k * (1 + √F.q'.trace) * F.m t (fun u => exp (-π * (‖u‖ / w) ^ 2)) ≤ exp (k ^ 2) * (1 + √n) * w ^ (k + 1) := by
  have p : 0 < w := by linarith
  have h := F.q'_nonneg.smul (inv_nonneg.2 (sq_nonneg w))
  have a := atom_le (K := 1) F.g (w ^ 2 • F.q) h t (f := fun u => exp (-π * (‖u‖ / w) ^ 2)) (by fun_prop) p (by simp)
  have b := form_flow_le F.g (F.q_nonneg.smul (sq_nonneg w)) h (one_le_pow₀ (n := 2) hw) t
  rw [inv_smul_smul₀ (by positivity), smul_inv_smul₀ (by positivity), ← BallForms.Q] at b
  rw [smul_inv_smul₀ (by positivity), quad_smul, mul_left_comm, mul_div_cancel_left₀ _ (by positivity), one_mul] at a
  have Q0 := quad_nonneg F.Q_posDef.posSemidef t
  have B0 := bellMass_nonneg (q := (w ^ 2)⁻¹ • F.q')
  have c : F.m t (fun u => exp (-π * (‖u‖ / w) ^ 2)) ≤ exp (-((√(quad F.Q t) / w) ^ 2)) * bellMass ((w ^ 2)⁻¹ • F.q') := by
    refine (le_of_abs_le a).trans ?_
    rw [div_pow, sq_sqrt Q0, ← neg_div]
    gcongr; nlinarith [two_le_pi]
  have d := bellMass_le h
  rw [trace_smul, smul_eq_mul, inv_mul_eq_div, sqrt_div' _ (sq_nonneg w), sqrt_sq p.le] at d
  have e (x : ℝ) : 1 + x ≤ w * (1 + x / w) := by rw [mul_add, mul_div_cancel₀ _ p.ne']; linarith
  grw [c, e √(quad F.Q t), e √F.q'.trace, ← d, ← pow_le_exp k (x := √(quad F.Q t) / w) (by positivity)]
  exact le_of_eq (by rw [mul_pow]; ring)

variable (n) in
theorem m_le (k : ℕ) : ∃ C > 0, ∀ {j} (F : BallForms n j) (t) {f : Euc (Fin n) → ℝ} {K}, (∀ u, (1 + ‖u‖) ^ (k * 2 + 1) * |f u| ≤ K) →
    (1 + √(quad F.Q t)) ^ k * √(1 + √F.q'.trace) * |F.m t f| ≤ C * K := by
  refine ⟨exp π * (exp ((k * 2 : ℕ) ^ 2) * (1 + √n)) + 1, by positivity, fun {j} F t f K l => ?_⟩
  have K0 : 0 ≤ K := le_trans (by positivity) (l 0)
  have Y1 : 1 ≤ (1 + √(quad F.Q t)) ^ k * √(1 + √F.q'.trace) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (by simp)
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, 1 ≤ w ∧ w ^ (k * 2 + 1) = (1 + √(quad F.Q t)) ^ k * √(1 + √F.q'.trace) :=
    ⟨_, one_le_rpow Y1 (by positivity), rpow_inv_natCast_pow (by positivity) (by simp)⟩
  have b := m_bell_le F t (k * 2) hw
  rw [pow_mul, ← sq_sqrt (x := 1 + √F.q'.trace) (by positivity), ← mul_pow, e] at b
  generalize (1 + √(quad F.Q t)) ^ k * √(1 + √F.q'.trace) = Y at *
  have Y0 : 0 < Y := by linarith
  rw [sq, mul_right_comm, mul_le_mul_iff_left₀ Y0] at b
  have split (u) : |f u| ≤ K * exp π * exp (-π * (‖u‖ / w) ^ 2) + K / Y := by
    rcases le_total ‖u‖ w with h | h
    · refine le_add_of_le_of_nonneg (((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by simp))).trans (l u)).trans ?_) (by positivity)
      rw [mul_assoc, ← exp_add]
      exact le_mul_of_one_le_right K0 (one_le_exp (by nlinarith [pi_pos, pow_le_one₀ (n := 2) (by positivity) (div_le_one_of_le₀ h (by positivity))]))
    · exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' Y0).2 (le_trans (by rw [← e]; gcongr; linarith) (l u)))
  have i := (integrable_of_abs_le (μ := gauss F.q') (by fun_prop) fun v => abs_bell_le (‖F.pos t + v‖ / w)).const_mul (K * exp π)
  have c := norm_integral_le_of_norm_le (G := ℝ) (i.add (integrable_const (K / Y))) (.of_forall fun v => split (F.pos t + v))
  rw [integral_add' i (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, norm_eq_abs] at c
  have d : exp (-π * F.quad t) ≤ 1 := exp_le_one_iff.2 (by nlinarith [pi_pos, show 0 ≤ F.quad t from quad_nonneg F.q_nonneg t])
  rw [BallForms.m] at b ⊢
  grw [abs_mul, abs_exp, c]
  linear_combination K * exp π * b + K * d + exp (-π * F.quad t) * mul_div_cancel₀ K Y0.ne'

theorem le_sqrt_of_spaced {f : FramedBall n N j} (s : f.ball.Spaced R) (l : N.size ≤ R) {a : f.Atom} (h : a.1 ≠ 0) : (R ^ 2)⁻¹ ≤ √(quad f.Q (f.coord a)) := by
  have o : 1 ≤ R := le_trans (mod_cast NeZero.one_le) l
  have e : pt a.1 = (N.den : ℝ) • f.coord a := funext fun i => (mul_div_cancel₀ _ (NeZero.ne _)).symm
  have := AtomicBall.spaced_ball.1 s _ h
  have p := quad_nonneg f.Q_posDef.posSemidef (f.coord a)
  grw [e, quad_smul_vec, den_le_size, l] at this
  refine le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  linear_combination R * this + o

theorem sum_atoms_le {f : FramedBall n N j} (s : f.ball.Spaced R) (l : N.size ≤ R) {g : f.Atom → ℝ} (h : ∀ a, (1 + √(quad f.Q (f.coord a))) ^ (n + 2) * |g a| ≤ K) :
    Summable g ∧ |∑' a, g a| ≤ R ^ n * (2 * (2 * R ^ 2 + 1) ^ n) * K := by
  classical
  have o : 1 ≤ R := le_trans (mod_cast NeZero.one_le) l
  have K0 : 0 ≤ K := le_trans (by positivity) (h 0)
  obtain ⟨A, e⟩ := exists_gram f.Q_posDef.posSemidef
  have e (t) : √(quad f.Q t) = ‖WithLp.toLp 2 (A *ᵥ t)‖ := by rw [← sqrt_sq (norm_nonneg _), norm_sq_eq_dot, e, quad_gram]
  have key (u : Finset f.Atom) : ∑ a ∈ u, ‖g a‖ ≤ R ^ n * (2 * (2 * R ^ 2 + 1) ^ n) * K := by
    have c : (Fintype.card f.tors : ℝ) ≤ N.size ^ n := mod_cast (Fintype.card_subtype_le _).trans (by simp)
    grw [← Finset.sum_fiberwise u Prod.snd, Finset.sum_le_card_nsmul _ _ (2 * (2 * R ^ 2 + 1) ^ n * K), nsmul_eq_mul, Finset.card_univ, c, l, mul_assoc (R ^ n)]
    intro x _
    have := sum_le_of_apart (s := {a ∈ u | a.2 = x}) (p := fun a => WithLp.toLp 2 (A *ᵥ f.coord a)) (d := n) (ε := (R ^ 2)⁻¹) 0 (by simpa using f.rank_le)
      (by positivity) fun a ha b hb ne => (le_sqrt_of_spaced s l (a := a - b) (sub_ne_zero.2 fun z => ne (Prod.ext z (by simp_all)))).trans_eq
        (by rw [e, map_sub, mulVec_sub, WithLp.toLp_sub])
    simp only [sub_zero, div_inv_eq_mul, ← e] at this
    grw [← this, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => (le_inv_mul_iff₀ (by positivity)).2 (h a)
  have s := summable_of_sum_le (fun _ => norm_nonneg _) key
  exact ⟨s.of_norm, (norm_tsum_le_tsum_norm s).trans (s.tsum_le_of_sum_le key)⟩

variable (n) in
theorem mass_le : ∃ k C : ℕ, ∀ {N} {B : AtomicBall n N} {R}, B.Spaced R → N.size ≤ R → ∀ φ : Test (Fin n) ℝ, √(1 + √B.q'.trace) * |B.mass φ| ≤ big R ^ C * φ.seminorm k := by
  obtain ⟨c, -, h⟩ := m_le n (n + 2)
  have b : Bounded (fun R : ℝ => R) fun R => R := .self
  refine ⟨(n + 2) * 2 + 1, (show Bounded (fun R : ℝ => R) fun R => R ^ n * (2 * (2 * R ^ 2 + 1) ^ n) * c by bounded).exists_le.imp fun C hC N B R s l φ => ?_⟩
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have := φ.seminorm_nonneg ((n + 2) * 2 + 1)
  grw [← hC R, mul_assoc _ c, ← abs_of_nonneg (sqrt_nonneg (1 + _)), ← abs_mul, AtomicBall.mass_ball, ← tsum_mul_left]
  refine (sum_atoms_le s l fun a => ?_).2
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
  exact h _ _ fun u => φ.le_seminorm _ (N.point (u, _))

variable (n) in
theorem zeroMass_le : ∃ k, ∃ C > 0, ∀ {N} (B : AtomicBall n N) (φ : SchwartzMap (Euc (Fin n)) ℝ),
    √(1 + √B.q'.trace) * |B.zeroMass φ| ≤ C * Schwartz.size k φ ∧ |B.zeroMass φ - φ 0| ≤ C * Schwartz.size k φ * √B.q'.trace := by
  obtain ⟨c, p, h⟩ := m_le n 0
  obtain ⟨c', p', h'⟩ := exists_abs_integral_le n 1
  refine ⟨1, max c c', lt_max_of_lt_left p, fun {N} B φ => ?_⟩
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have s := Schwartz.size_nonneg 1 φ
  constructor
  · grw [← le_max_left]
    simpa [BallForms.m, BallForms.quad, AtomicBall.zeroMass] using h f.toBallForms 0 (Schwartz.apply_le_size φ 1)
  have l (v) : |φ v - φ 0| ≤ Schwartz.size 1 φ * ‖v‖ ^ 1 := by
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (x := 0) (y := v) (C := Schwartz.size 1 φ) (fun _ _ => φ.differentiableAt)
      (fun u _ => by simpa using (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans (Schwartz.le_size φ (le_refl 1) u)) trivial trivial
  have := h' f.q'_nonneg s l
  rw [integral_sub (integrable_of_abs_le φ.continuous (φ.norm_le_seminorm ℝ)) (integrable_const _), integral_const, probReal_univ, one_smul] at this
  grw [← le_max_right]
  exact this.trans_eq (by rw [AtomicBall.q'_ball]; ring)

variable (n) in
theorem narrow_le : ∃ C : ℕ, ∀ {N} {B : AtomicBall n N} {R K a} {φ : SchwartzMap (Euc (Fin n)) ℝ}, B.Spaced R → N.size ≤ R → a ≤ 0 → (∀ u, |φ u| ≤ K) →
    (∀ u, φ u ≠ 0 → 2 * ‖u‖ ≤ (R ^ 2)⁻¹) → |(B.move a).mass (Test.cell φ 0 N.mod) - (B.move a).zeroMass φ| ≤ big R ^ C * (K * bellMass B.q' * exp a) := by
  classical
  have b : Bounded (fun R : ℝ => R) fun R => R := .self
  refine (show Bounded (fun R : ℝ => R) fun R => R ^ n * (2 * (2 * R ^ 2 + 1) ^ n) * (exp ((n + 3 : ℕ) ^ 2) * R ^ 2) by bounded).exists_le.imp
    fun C hC N B R K a φ s l ha hK narrow => ?_
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have o : 1 ≤ R := le_trans (mod_cast NeZero.one_le) l
  have K0 := (abs_nonneg _).trans (hK 0)
  have B0 := bellMass_nonneg (q := f.q')
  have cell (u x) : Test.cell φ 0 N.mod (N.point (u, x)) = if x = 0 then φ u else 0 := by
    rw [Test.cell_apply _ _ (NeZero.ne _), sub_zero]
    exact if_congr ⟨fun h => (Window.inCell_lift x).unique (Window.inCell_zero.2 h), fun h => by simp [h, Window.point]⟩ rfl rfl
  let g (t : f.Atom) := (f.flow a).m (f.coord t) fun u => Test.cell φ 0 N.mod (N.point (u, (f.addr t).2))
  obtain ⟨sm, le⟩ := sum_atoms_le (g := fun t => if t = 0 then 0 else g t) (K := exp ((n + 3 : ℕ) ^ 2) * R ^ 2 * (K * bellMass f.q' * exp a)) s l fun t => by
    split_ifs with t0
    · rw [abs_zero, mul_zero]; positivity
    by_cases z : (f.addr t).2 = 0; swap
    · simp only [g, cell, z, ite_false, BallForms.m, integral_zero, mul_zero, abs_zero]; positivity
    have long := le_sqrt_of_spaced s l (a := t) fun h => t0 (Prod.ext h (by simpa [h, ← Pi.zero_def] using z))
    have sq := sq_sqrt (quad_nonneg f.Q_posDef.posSemidef (f.coord t))
    have x0 := sqrt_nonneg (quad f.Q (f.coord t))
    generalize √(quad f.Q (f.coord t)) = x at *
    have m := atom_le (K := K * exp (π * (x / 2 / exp a) ^ 2)) f.g f.q f.q'_nonneg (f.coord t) φ.continuous (exp_pos a) fun u => by
      by_cases h : φ u = 0
      · rw [h, abs_zero]; positivity
      rw [mul_assoc, ← exp_add, neg_mul, ← sub_eq_add_neg]
      exact (hK u).trans (le_mul_of_one_le_right K0 (one_le_exp (sub_nonneg.2 (by gcongr; linarith [narrow u h]))))
    have m : |g t| ≤ K * exp (-((x / exp a) ^ 2)) * bellMass f.q' := by
      refine (le_of_eq ?_).trans (m.trans ?_)
      · simp only [g, cell, z, ite_true, BallForms.m, BallForms.flow, BallForms.quad, BallForms.pos_apply, ← exp_nat_mul, smul_mulVec, dotProduct_smul,
          neg_mul 2 a, exp_neg, Nat.cast_ofNat, smul_eq_mul, quad, inv_mul_eq_div, mul_div_assoc]
      · rw [mul_assoc K, ← exp_add, ← BallForms.Q, ← sq]
        gcongr
        linear_combination (x / exp a) ^ 2 * (3 / 4) * two_le_pi + sq_nonneg (x / exp a) / 2
    have one : 1 ≤ (1 + x / exp a) * (R ^ 2 * exp a) := by
      grw [← long, ← le_add_of_nonneg_left (zero_le_one' ℝ)]
      exact le_of_eq (by field_simp)
    grw [m, ← pow_le_exp (n + 3) (x := x / exp a) (by positivity)]
    nth_grw 1 [le_div_self x0 (exp_pos a) (exp_le_one_iff.2 ha)]
    exact (le_mul_of_one_le_right (by positivity) one).trans_eq (by rw [pow_succ _ (n + 2)]; ring)
  have e := (sm.congr_cofinite ((Filter.eventually_cofinite_ne 0).mono fun t h => by simp [h]) : Summable g).tsum_eq_add_tsum_ite 0
  have g0 : g 0 = (f.move a).ball.zeroMass φ := by
    simp only [g, map_zero, cell]
    simp [BallForms.m, BallForms.quad, AtomicBall.zeroMass, FramedBall.move]
  grw [AtomicBall.q'_ball, ← hC R, mul_assoc, ← le, AtomicBall.move_ball, AtomicBall.mass_ball, ← g0]
  exact (congrArg abs (sub_eq_of_eq_add' e)).le

end Grand.HodgeSignConclusion
