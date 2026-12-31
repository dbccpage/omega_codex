import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.DecompletedCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {E : Type} [NormedRing E] [IsUltrametricDist E]

private theorem norm_add_le_of_norm_le_of_norm_le₂ {x y : E} {M : ℝ} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x + y‖ ≤ M := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)

private theorem norm_le_one_of_norm_sub_one_le_one (o : ‖(1 : E)‖ ≤ 1) {x : E} (a : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by simpa using norm_add_le_of_norm_le_of_norm_le₂ a o
variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] E]

omit [IsUltrametricDist E] in
private theorem norm_smul_le_of_norm_mul_prime_pow_le_one {a : ℚ_[p]} {x : E} {k : ℕ} {δ : ℝ} (ha : ‖a‖ * p ^ k ≤ 1) (hx : ‖x‖ ≤ p ^ k * δ) : ‖a • x‖ ≤ δ := by
  have p0 : (0 : ℝ) < p ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
  have : 0 ≤ δ := nonneg_of_mul_nonneg_right ((norm_nonneg x).trans hx) p0
  exact (norm_smul_le a x).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg a)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left this ha))

omit [IsUltrametricDist E] in
private theorem norm_natCast_padic_smul_le (n : ℕ) {x : E} {δ : ℝ} (h : ‖x‖ ≤ δ) : ‖(n : ℚ_[p]) • x‖ ≤ δ :=
  norm_smul_le_of_norm_mul_prime_pow_le_one (k := 0) (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] n) (by simpa using h)

private theorem norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime {x : ℤ_[p]} (hx : ‖x‖ < (p : ℝ)⁻¹) : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := norm_coe_le_inv_prime_pow_two_of_norm_lt hx
variable [CompleteSpace E] (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p)
include ex hp

private theorem exp_natCast_smul_eq_exp_pow_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (n : ℕ) : exp ((n : ℚ_[p]) • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ((ex p E hp o).1 _ _ (norm_natCast_padic_smul_le n h) h).2.2 ((Commute.refl x).smul_left _), ih, pow_succ]
variable {G : Type} [Group G] [MulSemiringAction G E] {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩)
include h

private theorem smul_eq_self_of_smul_exp_eq_atEveryPrime {s : G} {x : E} (n : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (f : s • exp x = exp x) : s • x = x := by
  have := ((ex p E hp h.one).1 _ _ ((h.iso s x).trans_le n) n).2.1
  rwa [← act_exp_atEveryPrime ex hp h.one h.iso s n, f, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this

omit ex hp [IsUltrametricDist E] [NormedAlgebra ℚ_[p] E] [CompleteSpace E] in
private theorem smul_eq_self_of_ker_and_generator_fix {g : G} (g1 : κ g = 0) (g2 : (χ g : ℤ_[p]) = 1 + e) {b : E} (f : ∀ s ∈ χ.ker, s • b = b) (fg : g • b = b) (s : G) : s • b = b := by
  obtain ⟨-, ⟨t, t1, t2⟩, -, dn⟩ := dn_holds₂ p G E _ κ χ k e H 𝒩 h
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))
  obtain ⟨N, hN, c⟩ := h.con b ε ε0
  obtain ⟨i, j, a, ha, n, hn, rfl, -⟩ := dn t g s t1 t2 g1 g2 N hN 1 one_pos
  have w : (t ^ i * g ^ j * a) • b = b := show _ ∈ MulAction.stabilizer G b from mul_mem (mul_mem (pow_mem (f t t2) _) (pow_mem fg _)) (f a ((h.ker a).1 ha).2)
  rw [mul_smul]; nth_rw 2 [← w]
  rw [← smul_sub, h.iso]
  simpa using c n hn

private theorem cocycle_eq_exp_smul_mul_exp_smul_atEveryPrime {u : G → E} (co : ∀ s t, u (s * t) = u s * s • u t) (cn : IsContinuousAtOne 𝒩 u) (n1 : ∀ s, ‖u s‖ ≤ 1) (uH : ∀ s ∈ H, u s = 1) (fk : ∀ s, ∀ t ∈ χ.ker, t • u s = u s)
    {t g : G} (t1 : κ t = p ^ k) (t2 : χ t = 1) (g1 : κ g = 0) (g2 : (χ g : ℤ_[p]) = 1 + e) (fg : g • u g = u g) {θ Θ : E} (a1 : ‖θ‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2)) (a2 : ‖Θ‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2))
    {m : ℤ_[p]} (m1 : ‖m‖ < (p : ℝ)⁻¹) (m2 : exp (m : ℚ_[p]) = (χ g : ℤ_[p])) (e1 : u t = exp ((κ t : ℚ_[p]) • θ)) (e2 : u g = exp ((m : ℚ_[p]) • Θ))
    (s : G) (l : ℤ_[p]) (l1 : ‖l‖ < (p : ℝ)⁻¹) (l2 : exp (l : ℚ_[p]) = (χ s : ℤ_[p])) : u s = exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p2 : ((p : ℝ)⁻¹ ^ 2) ≤ 1 := inv_prime_pow_two_lt_one.le
  have o : ‖(1 : ℚ_[p])‖ ≤ 1 := by simp
  have lk : ∀ (s : G) (l : ℤ_[p]), ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → ‖(l : ℚ_[p]) • Θ‖ ≤ ((p : ℝ)⁻¹ ^ 2) := fun s l l1 l2 => by
    obtain ⟨l', b1, b2, -, b4⟩ := h.exists_log_character_norm_eq_atEveryPrime ex hp s
    refine norm_smul_le_of_norm_mul_prime_pow_le_one ?_ a2
    rwa [← exp_norm_atEveryPrime ex hp o (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime l1), l2, ← b2, exp_norm_atEveryPrime ex hp o (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime b1)]
  have up : ∀ r : G, r • u r = u r → ∀ i : ℕ, u (r ^ i) = u r ^ i := fun r f i => by
    induction i with
    | zero => simpa using uH 1 (one_mem _)
    | succ i ih => rw [pow_succ', co, ih, smul_pow', f, pow_succ']
  obtain ⟨-, -, -, dn⟩ := dn_holds₂ p G E _ κ χ k e H 𝒩 h
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))
  obtain ⟨N, hN, c⟩ := cn ε ε0
  obtain ⟨i, j, a, ha, n, hn, hs, -, -, hi, hj⟩ := dn t g s t1 t2 g1 g2 N hN (ε / p ^ k) (by positivity)
  have b1 := norm_smul_le_of_norm_mul_prime_pow_le_one (h.kn t) a1
  have b2 := lk g m m1 m2
  have b3 := norm_smul_le_of_norm_mul_prime_pow_le_one (h.kn s) a1
  have b4 := lk s l l1 l2
  have w : u (t ^ i * g ^ j * a) = exp ((i : ℚ_[p]) • (κ t : ℚ_[p]) • θ) * exp ((j : ℚ_[p]) • (m : ℚ_[p]) • Θ) := by
    rw [co, uH a ha, smul_one, mul_one, co, fk _ _ (pow_mem t2 i), up t (fk t t t2), up g fg, exp_natCast_smul_eq_exp_pow_atEveryPrime ex hp h.one b1, exp_natCast_smul_eq_exp_pow_atEveryPrime ex hp h.one b2, e1, e2]
  have d1 : ‖u s - u (t ^ i * g ^ j * a)‖ ≤ ε := by
    rw [hs, co _ n, ← mul_sub_one, ← smul_one (t ^ i * g ^ j * a), ← smul_sub]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n1 _)).trans ?_)
    rw [h.iso, ← uH 1 (one_mem _)]; exact c n hn
  have sm : ∀ (z : ℚ_[p]) (x : E), ‖z‖ ≤ ε / p ^ k → ‖x‖ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2) → ‖z • x‖ ≤ ε := fun z x hz hx => by
    refine (norm_smul_le z x).trans ((mul_le_mul hz hx (norm_nonneg _) (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]; exact mul_le_of_le_one_right ε0.le p2
  have d2 : ‖exp ((i : ℚ_[p]) • (κ t : ℚ_[p]) • θ) - exp ((κ s : ℚ_[p]) • θ)‖ ≤ ε := by
    rw [((ex p E hp h.one).1 _ _ (norm_natCast_padic_smul_le i b1) b3).2.1, smul_smul, ← sub_smul]
    refine sm _ _ ?_ a1
    rw [norm_sub_rev, t1]; exact_mod_cast hi
  have d3 : ‖exp ((j : ℚ_[p]) • (m : ℚ_[p]) • Θ) - exp ((l : ℚ_[p]) • Θ)‖ ≤ ε := by
    rw [((ex p E hp h.one).1 _ _ (norm_natCast_padic_smul_le j b2) b4).2.1, smul_smul, ← sub_smul]
    refine sm _ _ ?_ a2
    rw [← smul_eq_mul, ← ((ex p _ hp o).1 _ _ (norm_natCast_padic_smul_le j (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime m1)) (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime l1)).2.1, exp_natCast_smul_eq_exp_pow_atEveryPrime ex hp o (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime m1), m2, l2, norm_sub_rev, g2]; exact_mod_cast hj
  have en : ∀ {x : E}, ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2) → ‖exp x‖ ≤ 1 := fun hx => norm_le_one_of_norm_sub_one_le_one h.one ((exp_norm_atEveryPrime ex hp h.one hx).trans_le (hx.trans p2))
  have := norm_add_le_of_norm_le_of_norm_le₂ d1 (norm_add_le_of_norm_le_of_norm_le₂ ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (en (norm_natCast_padic_smul_le (p := p) j b2))).trans d2))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (en b3)).trans d3)))
  rw [w, sub_mul, mul_sub] at this
  simpa using this

end

theorem decompleted_cocycle_of_padicExponential_atEveryPrime : PadicExponentialAtEveryPrime → Decompletion₂ → DecompletedCocycleOperatorsAtEveryPrime := by
  have ey := ey_holds₂_atEveryPrime
  intro ex dc p _ hp G E _ _ _ _ _ o iso _ κ χ k e H 𝒩 δ u g h hδ co cn nu uH fk g1 g2 fg
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p : ℚ_[p]) ^ k ≠ 0 := by simp [(Fact.out : p.Prime).ne_zero]
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (nu 1)
  have δ6 : δ ≤ ((p : ℝ) ^ 6)⁻¹ := by rwa [← one_div, le_div_iff₀ (by positivity)]
  have w : ((p : ℝ) ^ 6)⁻¹ ≤ ((p : ℝ)⁻¹ ^ 2) := inv_prime_pow_le_inv_prime_pow_two (by omega)
  have n1 : ∀ s, ‖u s‖ ≤ 1 := fun s => norm_le_one_of_norm_sub_one_le_one o ((nu s).trans (δ6.trans (w.trans (inv_prime_pow_two_lt_one.le))))
  obtain ⟨-, ⟨t, t1, t2⟩, -⟩ := dn_holds₂ p G E _ κ χ k e H 𝒩 h
  obtain ⟨x, x1, x2⟩ := (ex p E hp o).2 _ ((nu t).trans (δ6.trans w))
  obtain ⟨y, y1, y2⟩ := (ex p E hp o).2 _ ((nu g).trans (δ6.trans w))
  obtain ⟨m, m1, m2, m3, -⟩ := h.exists_log_character_norm_eq_atEveryPrime ex hp g
  rw [g2, add_sub_cancel_left] at m3
  have x3 : ‖x‖ ≤ δ := by rw [← exp_norm_atEveryPrime ex hp o x1, x2]; exact nu t
  have y3 : ‖y‖ ≤ δ := by rw [← exp_norm_atEveryPrime ex hp o y1, y2]; exact nu g
  have m0 : (m : ℚ_[p]) = 0 ↔ e = 0 := by rw [PadicInt.coe_eq_zero, ← norm_eq_zero, m3, norm_eq_zero]
  have me : ‖(m : ℚ_[p])⁻¹‖ ≤ p ^ k ∧ ‖(e : ℚ_[p])‖ ≤ ((p : ℝ) ^ 6)⁻¹ := by
    rw [norm_inv, PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt, m3]
    rcases h.big with r | ⟨r, r'⟩
    · simp [r]
    · rw [r', norm_pow, PadicInt.norm_p, inv_pow, inv_inv]; exact ⟨le_rfl, inv_anti₀ (by positivity) (pow_le_pow_right₀ p1.le r)⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((p : ℚ_[p]) ^ k)⁻¹ • x := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (m : ℚ_[p])⁻¹ • y := ⟨_, rfl⟩
  have a1 : ‖θ‖ ≤ p ^ k * δ := hθ ▸ (norm_smul_le _ _).trans (mul_le_mul (by simp) x3 (norm_nonneg _) (by positivity))
  have a2 : ‖Θ‖ ≤ p ^ k * δ := hΘ ▸ (norm_smul_le _ _).trans (mul_le_mul me.1 y3 (norm_nonneg _) (by positivity))
  have xθ : (p : ℚ_[p]) ^ k • θ = x := by rw [hθ, smul_inv_smul₀ p0]
  have yΘ : (m : ℚ_[p]) • Θ = y := by
    by_cases z : (m : ℚ_[p]) = 0
    · rw [z, zero_smul, eq_comm, ← norm_eq_zero, ← exp_norm_atEveryPrime ex hp o y1, y2, uH g ((h.ker g).2 ⟨g1, Units.ext (by simp [g2, m0.1 z])⟩), sub_self, norm_zero]
    · rw [hΘ, smul_inv_smul₀ z]
  have ww : (p : ℝ) ^ k * δ ≤ p ^ k * ((p : ℝ)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left (δ6.trans w) (by positivity)
  have F := cocycle_eq_exp_smul_mul_exp_smul_atEveryPrime ex hp h co cn n1 uH fk t1 t2 g1 g2 fg (a1.trans ww) (a2.trans ww) m1 m2 (by rw [t1, ← x2, ← xθ]; simp) (by rw [yΘ, y2])
  have fx : ∀ s ∈ χ.ker, s • x = x := fun s hs => smul_eq_self_of_smul_exp_eq_atEveryPrime ex hp h x1 (x2 ▸ fk t s hs)
  have fy : ∀ s, s • y = y := smul_eq_self_of_ker_and_generator_fix h g1 g2 (fun s hs => smul_eq_self_of_smul_exp_eq_atEveryPrime ex hp h y1 (y2 ▸ fk g s hs)) (smul_eq_self_of_smul_exp_eq_atEveryPrime ex hp h y1 (y2 ▸ fg))
  have q1 : u g * g • x = x * (((χ g : ℤ_[p]) : ℚ_[p]) • u g) := by
    have c1 : χ (g * t * g⁻¹) = 1 := by simp [t2]
    have c2 := h.cocycleCondition₅ (g * t * g⁻¹) g
    rw [inv_mul_cancel_right, h.cocycleCondition₅, g1, t1, mul_zero, add_zero, zero_add] at c2
    have c3 := co (g * t * g⁻¹) g
    rw [inv_mul_cancel_right, co, fk _ _ c1, F (g * t * g⁻¹) 0 (by simp [(Fact.out : p.Prime).pos]) (by simp [c1]), ← x2, act_exp_atEveryPrime ex hp o iso g x1, PadicInt.coe_zero, zero_smul, exp_zero, mul_one] at c3
    have := (ey p E hp o _ ((iso g x).trans_le x1)).1 _ (u g) (norm_smul_le_of_norm_mul_prime_pow_le_one (h.kn (g * t * g⁻¹)) (a1.trans ww))
    rw [c3, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, ← c2] at this
    rw [this, ← xθ]; simp [mul_smul]
  have gx : g • x = x := (dc G E o iso (fixedSubringOfSubgroup E χ.ker) g _ ((p : ℝ) ^ 6)⁻¹ (isClosed_fixedRing_of_isometry iso _) (smul_mem_fxr_of_normal _ g) (h.s2 g g1 g2) (one_le_pow₀ p1.le)
      (by rw [← pow_mul, mul_inv_lt_iff₀ (by positivity), one_mul]; exact pow_lt_pow_right₀ p1 (by omega))).2 _ ⟨trivial, fk g⟩ _
      ⟨trivial, fun s hs => by rw [act_smul iso, fk g s hs]⟩ x ⟨trivial, fx⟩ ((nu g).trans δ6) (by
        rw [g2, PadicInt.coe_add, add_smul, PadicInt.coe_one, one_smul, add_sub_right_comm]
        exact norm_add_le_of_norm_le_of_norm_le₂ ((nu g).trans δ6) ((norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (n1 g)).trans me.2))) fg (by rw [act_smul iso, fg]) q1
  have f1 : ∀ s : G, s • θ = θ := fun s => by rw [hθ, act_smul iso, smul_eq_self_of_ker_and_generator_fix h g1 g2 fx gx]
  have f2 : ∀ s : G, s • Θ = Θ := fun s => by rw [hΘ, act_smul iso, fy]
  have q2 : y * x = x * (y + algebraMap ℚ_[p] E m) := by
    have nm : ‖algebraMap ℚ_[p] E m‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by
      rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) o).trans (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime m1))
    have := (ey p E hp o _ (norm_add_le_of_norm_le_of_norm_le₂ y1 nm)).1 y x y1
    rwa [((ex p E hp o).1 _ _ y1 nm).2.2 (Algebra.commute_algebraMap_right _ _), ← map_exp_of_continuous_atEveryPrime ex hp (by simp) o (algebraMap ℚ_[p] E) (continuous_algebraMap _ _) (norm_coe_le_inv_prime_sq_of_norm_lt_inv_prime_atEveryPrime m1) nm, m2, y2,
      ← Algebra.commutes, ← Algebra.smul_def, ← q1, gx, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, eq_comm] at this
  have n5 : ∀ z : E, ‖z‖ ≤ p ^ k * δ → ‖z‖ * p ^ 5 ≤ p ^ k := fun z hz => (mul_le_mul_of_nonneg_right hz (by positivity)).trans (by
    rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1.le (by omega)) δ0).trans hδ))
  refine ⟨θ, Θ, ⟨fun s => ⟨f1 s, f2 s⟩, fun z => ?_, fun b hb => ?_, fun s l l1 l2 => by simpa using F s l l1 l2⟩, a1, a2⟩
  · have z := mt m0.1 z
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← xθ, ← yΘ] at q2
    refine smul_right_injective E z (smul_right_injective E p0 ?_)
    simpa [smul_comm (m : ℚ_[p])] using q2
  · obtain ⟨r1, r2, r3⟩ := fixed_and_commute_of_intertwines_exp_atEveryPrime ex dc hp h (n5 _ a1) (n5 _ a2) f1 f2 (b := b) fun s l l1 l2 => by simpa [F s l l1 l2] using hb s
    refine ⟨r1, r2, ?_⟩
    by_cases z : e = 0
    · simp [hΘ, m0.2 z]
    · exact r3 z

end ProPGrothendieck.SenTheoryCharts
