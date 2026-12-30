import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p) {E E' : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedRing E'] [NormedAlgebra ℚ_[p] E'] [IsUltrametricDist E'] [CompleteSpace E']
include ex hp

theorem map_exp_of_continuous_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) (o' : ‖(1 : E')‖ ≤ 1) (f : E →+* E') (hf : Continuous f) {x : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (h' : ‖f x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : f (exp x) = exp (f x) := by
  refine (((ex p E hp o).1 x x h h).1.map f hf).unique ?_
  convert ((ex p E' hp o').1 _ _ h' h').1 using 1
  funext n
  simp only [Function.comp, map_inv_natCast_smul f ℚ_[p] ℚ_[p], map_pow]

theorem exp_norm_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : ‖exp x - 1‖ = ‖x‖ := by
  simpa using ((ex p E hp o).1 x 0 h (by simp)).2.1

theorem exp_unit_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : IsUnit (exp x) := by
  have h' : ‖-x‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by rwa [norm_neg]
  exact ⟨⟨exp x, exp (-x), by rw [← ((ex p E hp o).1 x _ h h').2.2 (Commute.refl x).neg_right]; simp, by rw [← ((ex p E hp o).1 _ x h' h).2.2 (Commute.refl x).neg_left]; simp⟩, rfl⟩

theorem exp_comm_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) {x b : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) (c : Commute b (exp x)) : Commute b x := by
  obtain ⟨a, a0, ha⟩ : ∃ a : ℚ_[p], a ≠ 0 ∧ ‖a • b‖ < 1 := by
    obtain ⟨a, a0, ha⟩ := NormedField.exists_norm_lt ℚ_[p] (r := (‖b‖ + 1)⁻¹) (by positivity)
    refine ⟨a, norm_pos_iff.1 a0, (norm_smul_le a b).trans_lt ?_⟩
    rw [lt_inv_comm₀ a0 (by positivity), ← one_div, lt_div_iff₀ a0] at ha
    nlinarith
  let u := Units.oneSub _ ha
  have u1 : ‖u.1‖ ≤ 1 := by
    show ‖1 - a • b‖ ≤ 1
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le o (by rw [norm_neg]; exact ha.le))
  have u2 : ‖u⁻¹.1‖ ≤ 1 := by
    have e : u⁻¹.1 = 1 + a • b * u⁻¹.1 := by
      have : (1 - a • b) * u⁻¹.1 = 1 := u.mul_inv
      rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at this
    have := IsUltrametricDist.norm_add_le_max 1 (a • b * u⁻¹.1)
    rw [← e, le_max_iff] at this
    rcases this with t | t
    · exact t.trans o
    · nlinarith [norm_mul_le (a • b) u⁻¹.1, norm_nonneg u⁻¹.1]
  let f : E →+* E := MulSemiringAction.toRingHom (ConjAct Eˣ) E (ConjAct.toConjAct u)
  have fe : ∀ y, f y = u.1 * y * u⁻¹.1 := fun y => rfl
  have h' : ‖f x‖ ≤ ((p : ℝ)⁻¹ ^ 2) := by
    rw [fe]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u2).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) u1).trans h)))
  have n := map_exp_of_continuous_atEveryPrime ex hp o o f (by show Continuous fun y => u.1 * y * u⁻¹.1; fun_prop) h h'
  have cu : Commute u.1 (exp x) := (Commute.one_left _).sub_left (c.smul_left a)
  rw [fe, cu.eq, Units.mul_inv_cancel_right] at n
  have := ((ex p E hp o).1 _ _ h' h).2.1
  rw [← n, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, fe, Units.mul_inv_eq_iff_eq_mul] at this
  have c2 : Commute (1 - u.1) x := (Commute.one_left _).sub_left this
  rw [show 1 - u.1 = a • b from sub_sub_cancel _ _] at c2
  simpa [a0] using c2.smul_left a⁻¹

theorem exp_log_atEveryPrime {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ 2 ∣ u - 1) : ∃ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ ∧ exp (l : ℚ_[p]) = u ∧ ‖l‖ = ‖u - 1‖ := by
  obtain ⟨x, hx, e⟩ := (ex p ℚ_[p] hp (by simp)).2 u (prime_sq_dvd_iff_norm_le_inv_prime_pow_two.1 h)
  exact ⟨⟨x, hx.trans inv_prime_pow_two_lt_one.le⟩, hx.trans_lt inv_prime_pow_two_lt_inv_prime, e, (exp_norm_atEveryPrime ex hp (by simp) hx).symm.trans (by rw [e]; rfl)⟩
variable {G : Type} [Group G] [MulSemiringAction G E]

theorem act_exp_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (s : G) {x : E} (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : s • exp x = exp (s • x) :=
  map_exp_of_continuous_atEveryPrime ex hp o o (MulSemiringAction.toRingHom G E s) (AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simp [iso]) h ((iso s x).trans_le h)

end

section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E]
variable {p : ℕ} [Fact p.Prime] {X : Subring E} {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p X κ χ k e H 𝒩)
include h

theorem TateSenConditions.exists_log_character_norm_eq_atEveryPrime (ex : PadicExponentialAtEveryPrime) (hp : 2 ≤ p) (s : G) : ∃ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ ∧ exp (l : ℚ_[p]) = (χ s : ℤ_[p]) ∧ ‖l‖ = ‖(χ s : ℤ_[p]) - 1‖ ∧ ‖(l : ℚ_[p])‖ * p ^ k ≤ 1 := by
  obtain ⟨c, hc⟩ := ((h.rng _ _).1 ⟨s, rfl, rfl⟩).2
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨l, a, b, n⟩ := exp_log_atEveryPrime ex hp (u := χ s) (by
    rw [hc]; rcases h.big with r | ⟨r, r'⟩
    · simp [r]
    · rw [r']; exact (pow_dvd_pow _ (by omega)).mul_right _)
  refine ⟨l, a, b, n, ?_⟩
  show ‖l‖ * _ ≤ _
  rw [n, hc]; rcases h.big with r | ⟨-, r⟩
  · simp [r]
  · rw [r, norm_mul, norm_pow, PadicInt.norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ this, one_pow, one_mul]; exact c.2

end

theorem fixed_and_commute_of_intertwines_exp_atEveryPrime (ex : PadicExponentialAtEveryPrime) (dc : Decompletion₂) {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
    {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩) {θ Θ b : E} (n1 : ‖θ‖ * p ^ 5 ≤ p ^ k) (n2 : ‖Θ‖ * p ^ 5 ≤ p ^ k) (f1 : ∀ s : G, s • θ = θ) (f2 : ∀ s : G, s • Θ = Θ)
    (q : ∀ s (l : ℤ_[p]), ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ) * s • b = b * (exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ))) :
    (∀ s : G, s • b = b) ∧ Commute b θ ∧ (e ≠ 0 → Commute b Θ) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have sm : ∀ (a : ℚ_[p]) (x : E), ‖a‖ * p ^ k ≤ 1 → ‖x‖ * p ^ 5 ≤ p ^ k → ‖a • x‖ ≤ ((p : ℝ) ^ 5)⁻¹ := fun a x ha hx => by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (norm_smul_le a x) (by positivity)).trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hx (norm_nonneg a)).trans ha)
  have w : ((p : ℝ) ^ 5)⁻¹ ≤ ((p : ℝ)⁻¹ ^ 2) := inv_prime_pow_le_inv_prime_pow_two (by omega)
  have key : ∀ (J : Subgroup G) [J.Normal] (s : G) (a : ℚ_[p]) (x : E), a ≠ 0 → ‖a‖ * p ^ k ≤ 1 → ‖x‖ * p ^ 5 ≤ p ^ k → (∀ s : G, s • x = x) → KernelImageSplittingBound nb s (FixedElements₂ J (Set.univ : Set E)) (p ^ 2) →
      (∀ t ∈ J, t • b = b) → exp (a • x) * s • b = b * exp (a • x) → Commute b x := fun J _ s a x a0 ha hx fx sl bJ eq => by
    have m := sm a x ha hx
    have fe : ∀ t : G, t • exp (a • x) = exp (a • x) := fun t => by rw [act_exp_atEveryPrime ex hp h.one h.iso t (m.trans w), act_smul h.iso, fx]
    have ne := (exp_norm_atEveryPrime ex hp h.one (m.trans w)).trans_le m
    have := (dc G E h.one h.iso (fixedSubringOfSubgroup E J) s _ ((p : ℝ) ^ 5)⁻¹ (isClosed_fixedRing_of_isometry h.iso J) (smul_mem_fxr_of_normal J s) sl (one_le_pow₀ p1.le)
      (by rw [← pow_mul, mul_inv_lt_iff₀ (by positivity), one_mul]; exact pow_lt_pow_right₀ p1 (by omega))).2 _ ⟨trivial, fun t _ => fe t⟩ _ ⟨trivial, fun t _ => fe t⟩ b ⟨trivial, bJ⟩ ne ne (fe s) (fe s) eq
    rw [this] at eq
    simpa [a0] using (exp_comm_atEveryPrime ex hp h.one (m.trans w) eq.symm).smul_right a⁻¹
  have q0 : ∀ s, χ s = 1 → exp ((κ s : ℚ_[p]) • θ) * s • b = b * exp ((κ s : ℚ_[p]) • θ) := fun s hs => by simpa using q s 0 (by simp [(Fact.out : p.Prime).pos]) (by simp [hs])
  have := h.normal
  obtain ⟨t, t1, t2⟩ := (h.rng (p ^ k) 1).2 ⟨dvd_rfl, by simp⟩
  have t2 : χ t = 1 := Units.ext t2
  have c1 : Commute b θ := key H t _ θ (by rw [t1]; simp [(Fact.out : p.Prime).ne_zero]) (h.kn t) n1 f1 (h.s1 t t1 t2) (fun s hs => by simpa [((h.ker s).1 hs).1] using q0 s ((h.ker s).1 hs).2) (q0 t t2)
  have u1 := fun s => exp_unit_atEveryPrime ex hp h.one ((sm _ θ (h.kn s) n1).trans w)
  have b1 : ∀ s ∈ χ.ker, s • b = b := fun s hs => (u1 s).mul_left_cancel ((q0 s hs).trans (c1.smul_right _).exp_right.eq)
  by_cases e0 : e = 0
  · refine ⟨fun s => b1 s (Units.ext ?_), c1, fun n => absurd e0 n⟩
    simpa [e0, sub_eq_zero] using ((h.rng _ _).1 ⟨s, rfl, rfl⟩).2
  obtain ⟨g, g1, g2⟩ := (h.rng 0 (1 + e)).2 ⟨dvd_zero _, by simp⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := h.exists_log_character_norm_eq_atEveryPrime ex hp g
  have c2 : Commute b Θ := key χ.ker g l Θ (fun z => e0 (by rw [g2, add_sub_cancel_left, PadicInt.coe_eq_zero.1 z, norm_zero] at l3; exact norm_eq_zero.1 l3.symm)) l4 n2 f2 (h.s2 g g1 g2) b1
    (by simpa [g1] using q g l l1 l2)
  refine ⟨fun s => ?_, c1, fun _ => c2⟩
  obtain ⟨l, l1, l2, -, l4⟩ := h.exists_log_character_norm_eq_atEveryPrime ex hp s
  exact ((u1 s).mul (exp_unit_atEveryPrime ex hp h.one ((sm _ Θ l4 n2).trans w))).mul_left_cancel ((q s l l1 l2).trans ((c1.smul_right _).exp_right.mul_right (c2.smul_right _).exp_right).eq)

end ProPGrothendieck.SenTheoryCharts
