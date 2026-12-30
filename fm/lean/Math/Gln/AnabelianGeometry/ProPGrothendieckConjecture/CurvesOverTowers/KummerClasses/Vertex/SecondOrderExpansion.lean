import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {x y : K} {c : ℝ}
theorem norm_add_le_of_norm_le_ultrametric₂ (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x + y‖ ≤ c := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem ultrametric_norm_add_lt₃ (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
theorem ultrametric_norm_sub_le₂ (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := sub_eq_add_neg x y ▸ norm_add_le_of_norm_le_ultrametric₂ a (by rwa [norm_neg])
theorem ultrametric_norm_sub_lt₂ (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := sub_eq_add_neg x y ▸ ultrametric_norm_add_lt₃ a (by rwa [norm_neg])
theorem norm_eq_of_norm_sub_lt_ultrametric₂ (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := le_antisymm (sub_add_cancel x y ▸ norm_add_le_of_norm_le_ultrametric₂ h.le le_rfl) (not_lt.1 fun l => (ultrametric_norm_sub_lt₂ l h).ne (by rw [sub_sub_cancel]))
theorem norm_eq_one_of_norm_sub_one_lt₂ (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by simpa using norm_eq_of_norm_sub_lt_ultrametric₂ (x := x) (y := 1) (by simpa)
theorem norm_pow_sub_one_le_of_lt_one (h : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by simpa using norm_pow_sub_pow_le_of_norm_le_one (norm_eq_one_of_norm_sub_one_lt₂ h).le norm_one.le n
omit [IsUltrametricDist K] in
theorem norm_mul_le_of_norm_le_one (a : ‖x‖ ≤ 1) : ‖x * y‖ ≤ ‖y‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) a)
theorem norm_mul_sub_one_le_max (h : ‖y - 1‖ < 1) : ‖x * y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by
  rw [show x * y - 1 = y * (x - 1) + (y - 1) by ring]
  exact norm_add_le_of_norm_le_ultrametric₂ ((norm_mul_le_of_norm_le_one (norm_eq_one_of_norm_sub_one_lt₂ h).le).trans (le_max_left _ _)) (le_max_right _ _)
theorem norm_inv_sub_one_eq (h : ‖y - 1‖ < 1) : ‖y⁻¹ - 1‖ = ‖y - 1‖ := by
  have := norm_eq_one_of_norm_sub_one_lt₂ h
  rw [← one_mul ‖y⁻¹ - 1‖, ← this, ← norm_mul, mul_sub, mul_inv_cancel₀ (norm_ne_zero_iff.1 (this.trans_ne one_ne_zero)), mul_one, norm_sub_rev]
theorem norm_div_sub_one_le_max (h : ‖y - 1‖ < 1) : ‖x / y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by rw [div_eq_mul_inv, ← norm_inv_sub_one_eq h]; exact norm_mul_sub_one_le_max (by rwa [norm_inv_sub_one_eq h])
theorem norm_add_one_pow_prime_sub_le {p : ℕ} (hp : p.Prime) (h : ‖x‖ ≤ 1) : ‖(x + 1) ^ p - 1 - x ^ p - p * x‖ ≤ ‖(p : K)‖ * ‖x‖ ^ 2 := by
  rw [add_pow_prime_eq' hp, ← Finset.add_sum_erase _ _ (a := 1) (by simp [hp.one_lt])]
  simp only [one_pow, mul_one, Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one, pow_one]
  rw [show ∀ s : K, x ^ p + 1 + p * (x + s) - 1 - x ^ p - p * x = p * s from fun s => by ring, norm_mul]
  refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_) (norm_nonneg _)
  rw [mul_comm]
  refine (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((norm_pow _ _).trans_le (pow_le_pow_of_le_one (norm_nonneg _) h ?_))
  simp at m; omega
end
variable {p : ℕ} [Fact p.Prime]
theorem one_lt_prime_real₃ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem inv_prime_lt_one_real : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_prime_real₃
theorem norm_root_of_unity_sub_one_bounds (hp : p ≠ 2) {π : Qb p} (h : (π + 1) ^ p = 1) (n : π ≠ 0) : ‖π‖ < 1 ∧ (p : ℝ)⁻¹ < ‖π‖ ∧ ‖π‖ ^ p = (p : ℝ)⁻¹ * ‖π‖ ∧ ‖π ^ p + p * π‖ < ‖π‖ ^ p := by
  have pp : p.Prime := Fact.out
  have q := inv_prime_lt_one_real (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans one_lt_prime_real₃)
  have n0 := norm_pos_iff.2 n
  have a : ‖π‖ ≤ 1 := by simpa using ultrametric_norm_sub_le₂ ((pow_eq_one_iff_of_nonneg (norm_nonneg (π + 1)) pp.ne_zero).1 (by rw [← norm_pow, h, norm_one])).le norm_one.le
  have b := norm_add_one_pow_prime_sub_le pp a
  rw [h, sub_self, zero_sub, ← neg_add', norm_neg, norm_prime_padicAlgClosure] at b
  have e : ‖(p : Qb p) * π‖ = (p : ℝ)⁻¹ * ‖π‖ := by rw [norm_mul, norm_prime_padicAlgClosure]
  have a' : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg n0.le pp.ne_zero).1 (by
    have := ultrametric_norm_sub_lt₂ (b.trans_lt (c := 1) (by nlinarith [pow_le_one₀ n0.le a (n := 2)])) (e.trans_lt (by nlinarith))
    rwa [add_sub_cancel_right, norm_pow] at this)
  have c : ‖π ^ p + p * π‖ < (p : ℝ)⁻¹ * ‖π‖ := b.trans_lt (mul_lt_mul_of_pos_left (by nlinarith) q0)
  have d : ‖π‖ ^ p = (p : ℝ)⁻¹ * ‖π‖ := by rw [← norm_pow, ← e, ← norm_neg (_ * _)]; exact norm_eq_of_norm_sub_lt_ultrametric₂ (by rwa [sub_neg_eq_add, norm_neg, e])
  refine ⟨a', ?_, d, d ▸ c⟩
  have := pow_le_pow_of_le_one n0.le a (show 3 ≤ p by have := pp.two_le; omega)
  rw [d] at this
  exact lt_of_mul_lt_mul_right (this.trans_lt (by nlinarith [mul_pos n0 n0])) n0.le
theorem artin_schreier_reduction_of_root (hp : p ≠ 2) {π x T : Qb p} (h : (π + 1) ^ p = 1) (n : π ≠ 0) (t : ‖T‖ ≤ 1) (k : ‖x ^ p - 1 - π ^ p * T‖ < ‖π‖ ^ p) : ‖(x - 1) / π‖ ≤ 1 ∧ ‖((x - 1) / π) ^ p - (x - 1) / π - T‖ < 1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨a, -, c, d⟩ := norm_root_of_unity_sub_one_bounds hp h n
  have n0 := norm_pos_iff.2 n
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans one_lt_prime_real₃)
  obtain ⟨Y, rfl⟩ : ∃ Y, x = π * Y + 1 := ⟨(x - 1) / π, by field_simp; ring⟩
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ n]
  have k1 : ‖(π * Y + 1) ^ p - 1‖ ≤ ‖π‖ ^ p := by simpa using norm_add_le_of_norm_le_ultrametric₂ k.le (y := π ^ p * T) (by rw [mul_comm, ← norm_pow]; exact norm_mul_le_of_norm_le_one t)
  have x1 : ‖π * Y‖ ≤ 1 := by simpa using ultrametric_norm_sub_le₂ ((pow_eq_one_iff_of_nonneg (norm_nonneg (π * Y + 1)) pp.ne_zero).1 (by rw [← norm_pow, norm_eq_one_of_norm_sub_one_lt₂ (k1.trans_lt (pow_lt_one₀ n0.le a pp.ne_zero))])).le norm_one.le
  have b := norm_add_one_pow_prime_sub_le pp x1
  rw [norm_prime_padicAlgClosure] at b
  have Y1 : ‖Y‖ ≤ 1 := not_lt.1 fun l => by
    have e : ‖(p : Qb p) * (π * Y)‖ = ‖π‖ ^ p * ‖Y‖ := by rw [norm_mul, norm_mul, norm_prime_padicAlgClosure, c, mul_assoc]
    have := ultrametric_norm_sub_le₂ (ultrametric_norm_sub_le₂ (k1.trans (le_mul_of_one_le_right (by positivity) l.le)) e.le) (b.trans (by rw [← e, norm_mul (p : Qb p), norm_prime_padicAlgClosure]; exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) x1 two_ne_zero) q0.le))
    rw [show ∀ a b c : Qb p, a - c - (a - b - c) = b from fun _ _ _ => by ring, mul_pow, norm_mul, norm_pow, norm_pow] at this
    exact (le_of_mul_le_mul_left this (by positivity)).not_gt (lt_self_pow₀ l pp.one_lt)
  refine ⟨Y1, lt_of_mul_lt_mul_left ?_ (pow_pos n0 p).le⟩
  have := ultrametric_norm_sub_lt₂ (ultrametric_norm_sub_lt₂ k (b.trans_lt (by
    rw [c, norm_mul, mul_pow]
    exact mul_lt_mul_of_pos_left ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) Y1)).trans_lt (by nlinarith)) q0))) ((norm_mul_le_of_norm_le_one Y1).trans_lt d)
  rw [mul_one, ← norm_pow π, ← norm_mul, norm_pow π]
  exact (congrArg norm (by ring)).trans_lt this
theorem norm_exp_sub_quadratic_le (hp : p ≠ 2) {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x - 1 - x - x ^ 2 / 2‖ ≤ p * ‖x‖ ^ 3 := by
  have s := (hasSum_nat_add_iff' 3).2 ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 x x h h).1
  have p1 := one_lt_prime_real₃ (p := p).le
  rw [show exp x - 1 - x - x ^ 2 / 2 = _ from by simpa [Finset.sum_range_succ, sub_sub, Algebra.smul_def, inv_mul_eq_div] using s.tsum_eq.symm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  have v : padicValNat p (n + 3).factorial ≤ n + 1 := by have := ex_val hp (n := n + 3) (by omega); omega
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), div_eq_inv_mul, norm_mul, ← map_inv₀, norm_algebraMap', ex_fac, norm_pow, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_pow_right₀ p1 v) (pow_le_pow_left₀ (norm_nonneg _) h n) (by positivity) (by positivity)).trans_eq (by rw [inv_pow]; field_simp; ring)) (by positivity)
variable {φ : ℕ → ℂ_[p]} {ρ : ℝ} {z : ℂ_[p]}
theorem Bd_th (h : Bd φ ρ) (r : 0 ≤ ρ) : Bd (th φ) ρ := ⟨by simp [th], fun k => (mul_le_mul_of_nonneg_right (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_natCast_le_one _ _)) (by positivity)).trans (h.2 k)⟩
theorem norm_term_le_of_Bd (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) (k : ℕ) : ‖φ k * z ^ k‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have p0 := one_pos.trans (one_lt_prime_real₃ (p := p))
  rw [norm_mul, norm_pow, inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm ‖z‖]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left n p0.le) k) (norm_nonneg _)).trans (h.2 k)
theorem hasSum_ser_of_Bd (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) : HasSum (fun k => φ k * z ^ k) (ser φ z) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) inv_prime_lt_one_real) (norm_term_le_of_Bd h n)).hasSum
theorem norm_ser_le_of_Bd (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) : ‖ser φ z‖ ≤ (p : ℝ)⁻¹ := IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
  rcases k with _ | k
  · simp [h.1]
  · exact (norm_term_le_of_Bd h n _).trans (pow_le_of_le_one (by positivity) inv_prime_lt_one_real.le k.succ_ne_zero)
theorem galois_smul_exp_ser (hp : p ≠ 2) (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) {σ : padicAbsGaloisGroup p} (f : ∀ k, σ • φ k = φ k) : σ • exp (ser φ z) = exp (ser φ (σ • z)) := by
  refine (act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul σ (norm_ser_le_of_Bd h n)).trans (congrArg exp (((hasSum_ser_of_Bd h n).map (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)).unique ?_))
  rw [show (galoisExtendCompletion σ) ∘ (fun k => φ k * z ^ k) = fun k => φ k * (σ • z) ^ k from funext fun k => (padicComplex_galois_smul_mul₂ σ _ _).trans (by rw [f, padicComplex_galois_smul_pow])]
  exact hasSum_ser_of_Bd h ((norm_padicAbsGalois_smul σ z).trans_le n)
theorem norm_two_eq_one_of_ne_two (hp : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  have := sl_n1 (p := p) (n := 2) fun d => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)
  rwa [← norm_algebraMap' ℂ_[p], map_natCast] at this
theorem second_order_estimate_at_zero (hp : p ≠ 2) (h : Bd φ ρ) (n : ‖z‖ ≤ ρ) {c : ℤ_[p]} (s : IsSimpleZeroOfDlogForm c φ z) {N : ℕ} {u : ℂ_[p]} {δ B : ℝ} (un : ‖u‖ ≤ δ) (d : δ ≤ (p : ℝ)⁻¹) (h1 : ‖N - zC p c‖ * δ ≤ B) (h2 : p * δ ^ 3 ≤ B) (h3 : B ≤ δ) :
    ‖(z * (1 + u)) ^ N * exp (ser φ (z * (1 + u))) / (z ^ N * exp (ser φ z)) - 1 - ser (th (th φ)) z * u ^ 2 / 2‖ ≤ B := by
  have E := ex_holds₂ p ℂ_[p] hp norm_one.le
  have p1 := one_lt_prime_real₃ (p := p)
  have q := inv_prime_lt_one_real (p := p)
  have r := (norm_nonneg z).trans n
  have d0 := (norm_nonneg u).trans un
  have d1 := d.trans q.le
  obtain ⟨l, ln, le⟩ := E.2 (1 + u) (by simpa using un.trans d)
  have lu : ‖l‖ ≤ δ := by rwa [← exp_norm ex_holds₂ hp norm_one.le ln, le, add_sub_cancel_left]
  have an : ‖z * (1 + u)‖ ≤ ρ := by rw [mul_comm]; exact (norm_mul_le_of_norm_le_one (norm_add_le_of_norm_le_ultrametric₂ norm_one.le (un.trans d1))).trans n
  have ns k := (IsUltrametricDist.norm_nsmul_le l k)
  have D := ultrametric_norm_sub_le₂ (norm_ser_le_of_Bd h an) (norm_ser_le_of_Bd h n)
  have e0 : exp (ser φ z) ≠ 0 := norm_ne_zero_iff.1 ((norm_eq_one_of_norm_sub_one_lt₂ ((exp_norm ex_holds₂ hp norm_one.le (norm_ser_le_of_Bd h n)).trans_lt ((norm_ser_le_of_Bd h n).trans_lt q))).trans_ne one_ne_zero)
  have e : (z * (1 + u)) ^ N * exp (ser φ (z * (1 + u))) / (z ^ N * exp (ser φ z)) = exp (N • l + (ser φ (z * (1 + u)) - ser φ z)) := by
    have := (E.1 _ _ D (norm_ser_le_of_Bd h n)).2.2 (.all _ _)
    rw [sub_add_cancel] at this
    rw [(E.1 _ _ ((ns N).trans ln) D).2.2 (.all _ _), ← padicComplex_exp_pow_eq_exp_nsmul hp ln, le, this, mul_pow]
    field_simp [s.1]
  have w := (norm_ser_le_of_Bd (Bd_th (Bd_th h r) r) n).trans q.le
  have S := (((hasSum_ser_of_Bd h an).sub (hasSum_ser_of_Bd h n)).sub ((hasSum_ser_of_Bd (Bd_th h r) n).mul_right l)).sub (((hasSum_ser_of_Bd (Bd_th (Bd_th h r) r) n).mul_right (l ^ 2)).div_const 2)
  have d3 : δ ^ 3 ≤ B := (le_mul_of_one_le_left (by positivity) p1.le).trans h2
  have g : ‖N • l + (ser φ (z * (1 + u)) - ser φ z) - ser (th (th φ)) z * l ^ 2 / 2‖ ≤ B := by
    have := norm_add_le_of_norm_le_ultrametric₂ (x := (N - zC p c) * l) ((norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left lu (norm_nonneg _)).trans h1)) (S.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
      have := (norm_mul_le_of_norm_le_one ((norm_term_le_of_Bd h n k).trans (pow_le_one₀ (by positivity) q.le))).trans ((norm_exp_sub_quadratic_le hp ((ns k).trans ln)).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((ns k).trans lu) 3) (by positivity)).trans h2))
      refine (congrArg norm ?_).trans_le this
      rw [← padicComplex_exp_pow_eq_exp_nsmul hp ln, le, th, th, th, nsmul_eq_mul, mul_pow]; ring)
    refine (congrArg norm ?_).trans_le this
    rw [eq_neg_of_add_eq_zero_left s.2.1, nsmul_eq_mul]; ring
  have hf {x : ℂ_[p]} : ‖ser (th (th φ)) z * x / 2‖ ≤ ‖x‖ := by rw [norm_div, norm_two_eq_one_of_ne_two hp, div_one]; exact norm_mul_le_of_norm_le_one w
  rw [e]
  generalize N • l + (ser φ (z * (1 + u)) - ser φ z) = G at g
  have l2 : ‖l ^ 2‖ ≤ δ ^ 2 := (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) lu 2)
  have G1 : ‖G‖ ≤ max B (δ ^ 2) := by simpa using norm_add_le_of_norm_le_ultrametric₂ (g.trans (le_max_left B (δ ^ 2))) (hf.trans (l2.trans (le_max_right _ _)))
  have G2 : ‖G‖ ≤ δ := G1.trans (max_le h3 (by nlinarith))
  have G3 : ‖G‖ ^ 2 ≤ B := by
    rw [sq]
    refine (mul_le_mul G1 G2 (norm_nonneg _) ((norm_nonneg _).trans G1)).trans ?_
    rw [max_mul_of_nonneg _ _ d0]
    exact max_le (mul_le_of_le_one_right ((norm_nonneg _).trans g) d1) (by nlinarith)
  have ul : ‖(l + u) * (exp l - 1 - l)‖ ≤ B := (norm_mul _ _).trans_le ((mul_le_mul (norm_add_le_of_norm_le_ultrametric₂ lu un) ((l1_q hp ln).trans (norm_pow l 2 ▸ l2)) (norm_nonneg _) d0).trans (by nlinarith))
  refine (congrArg norm ?_).trans_le (ultrametric_norm_sub_le₂ (norm_add_le_of_norm_le_ultrametric₂ ((l1_q hp (G2.trans d)).trans G3) g) (hf.trans ul))
  rw [le]; ring
end ProPGrothendieck.CurvesOverTowers
