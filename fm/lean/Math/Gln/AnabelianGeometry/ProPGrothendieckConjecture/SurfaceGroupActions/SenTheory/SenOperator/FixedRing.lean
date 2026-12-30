import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (ex : PadicExponential) (hp : p ≠ 2) {E E' : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedRing E'] [NormedAlgebra ℚ_[p] E'] [IsUltrametricDist E'] [CompleteSpace E']
include ex hp
theorem exp_nat (o : ‖(1 : E)‖ ≤ 1) (o' : ‖(1 : E')‖ ≤ 1) (f : E →+* E') (hf : Continuous f) {x : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) (h' : ‖f x‖ ≤ (p : ℝ)⁻¹) : f (exp x) = exp (f x) := by
  refine (((ex p E hp o).1 x x h h).1.map f hf).unique ?_
  convert ((ex p E' hp o').1 _ _ h' h').1 using 1
  funext n
  simp only [Function.comp, map_inv_natCast_smul f ℚ_[p] ℚ_[p], map_pow]
theorem exp_norm (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x - 1‖ = ‖x‖ := by
  simpa using ((ex p E hp o).1 x 0 h (by simp)).2.1
theorem exp_unit (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : IsUnit (exp x) := by
  have h' : ‖-x‖ ≤ (p : ℝ)⁻¹ := by rwa [norm_neg]
  exact ⟨⟨exp x, exp (-x), by rw [← ((ex p E hp o).1 x _ h h').2.2 (Commute.refl x).neg_right]; simp, by rw [← ((ex p E hp o).1 _ x h' h).2.2 (Commute.refl x).neg_left]; simp⟩, rfl⟩
theorem exp_comm (o : ‖(1 : E)‖ ≤ 1) {x b : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) (c : Commute b (exp x)) : Commute b x := by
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
  have h' : ‖f x‖ ≤ (p : ℝ)⁻¹ := by
    rw [fe]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u2).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) u1).trans h)))
  have n := exp_nat ex hp o o f (by show Continuous fun y => u.1 * y * u⁻¹.1; fun_prop) h h'
  have cu : Commute u.1 (exp x) := (Commute.one_left _).sub_left (c.smul_left a)
  rw [fe, cu.eq, Units.mul_inv_cancel_right] at n
  have := ((ex p E hp o).1 _ _ h' h).2.1
  rw [← n, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, fe, Units.mul_inv_eq_iff_eq_mul] at this
  have c2 : Commute (1 - u.1) x := (Commute.one_left _).sub_left this
  rw [show 1 - u.1 = a • b from sub_sub_cancel _ _] at c2
  simpa [a0] using c2.smul_left a⁻¹
theorem exp_log {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : ∃ l : ℤ_[p], ‖l‖ < 1 ∧ exp (l : ℚ_[p]) = u ∧ ‖l‖ = ‖u - 1‖ := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 : ‖(u : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨c, hc⟩ := h
    show ‖u - 1‖ ≤ _
    rw [hc, norm_mul, PadicInt.norm_p]; exact mul_le_of_le_one_right (by positivity) c.2
  obtain ⟨x, hx, e⟩ := (ex p ℚ_[p] hp (by simp)).2 u h1
  exact ⟨⟨x, hx.trans p1.le⟩, hx.trans_lt p1, e, (exp_norm ex hp (by simp) hx).symm.trans (by rw [e]; rfl)⟩
variable {G : Type} [Group G] [MulSemiringAction G E]
omit ex hp [IsUltrametricDist E] [CompleteSpace E] in
theorem act_smul (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (s : G) (a : ℚ_[p]) (x : E) : s • a • x = a • s • x := by
  have sc : Continuous fun x : E => s • x := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]
  refine (Padic.denseRange_ratCast p).induction_on a (isClosed_eq (sc.comp (by fun_prop)) (by fun_prop)) fun q => ?_
  exact map_ratCast_smul (MulSemiringAction.toRingHom G E s) ℚ_[p] ℚ_[p] q x
theorem act_exp (o : ‖(1 : E)‖ ≤ 1) (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (s : G) {x : E} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : s • exp x = exp (s • x) :=
  exp_nat ex hp o o (MulSemiringAction.toRingHom G E s) (AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simp [iso]) h ((iso s x).trans_le h)
end
section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E]
def fixedSubringOfSubgroup (E : Type) [NormedRing E] [MulSemiringAction G E] (H : Subgroup G) : Subring E where
  carrier := FixedElements₂ H Set.univ
  mul_mem' a b := ⟨trivial, fun s hs => by rw [smul_mul', a.2 s hs, b.2 s hs]⟩
  one_mem' := ⟨trivial, fun s _ => smul_one s⟩
  add_mem' a b := ⟨trivial, fun s hs => by rw [smul_add, a.2 s hs, b.2 s hs]⟩
  zero_mem' := ⟨trivial, fun s _ => smul_zero s⟩
  neg_mem' a := ⟨trivial, fun s hs => by rw [smul_neg, a.2 s hs]⟩
theorem isClosed_fixedRing_of_isometry (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (H : Subgroup G) : IsClosed (fixedSubringOfSubgroup E H : Set E) := by
  have : (fixedSubringOfSubgroup E H : Set E) = ⋂ s ∈ H, {x | s • x = x} := by ext x; simp only [Set.mem_iInter]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [this]
  exact isClosed_biInter fun s _ => isClosed_eq (AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]) continuous_id
theorem smul_mem_fxr_of_normal (H : Subgroup G) [h : H.Normal] (s : G) : ∀ x ∈ fixedSubringOfSubgroup E H, s • x ∈ fixedSubringOfSubgroup E H := fun x hx => ⟨trivial, fun t ht => by
  rw [← mul_smul, show t * s = s * (s⁻¹ * t * s) by group, mul_smul, hx.2 _ (by simpa using h.conj_mem t ht s⁻¹)]⟩
variable {p : ℕ} [Fact p.Prime] {X : Subring E} {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p X κ χ k e H 𝒩)
include h
theorem TateSenConditions.normal : H.Normal := ⟨fun n hn g => by
  obtain ⟨a, b⟩ := (h.ker n).1 hn
  have := h.cocycleCondition₅ g g⁻¹
  rw [mul_inv_cancel, ((h.ker 1).1 (one_mem _)).1] at this
  exact (h.ker _).2 ⟨by rw [h.cocycleCondition₅, h.cocycleCondition₅, map_mul, a, b]; simpa using this.symm, by simp [b]⟩⟩
theorem TateSenConditions.kn (s : G) : ‖(κ s : ℚ_[p])‖ * p ^ k ≤ 1 := by
  obtain ⟨c, hc⟩ := ((h.rng _ _).1 ⟨s, rfl, rfl⟩).1
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  show ‖κ s‖ * _ ≤ _
  rw [hc, norm_mul, norm_pow, PadicInt.norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ this, one_pow, one_mul]; exact c.2
theorem TateSenConditions.log (ex : PadicExponential) (hp : p ≠ 2) (s : G) : ∃ l : ℤ_[p], ‖l‖ < 1 ∧ exp (l : ℚ_[p]) = (χ s : ℤ_[p]) ∧ ‖l‖ = ‖(χ s : ℤ_[p]) - 1‖ ∧ ‖(l : ℚ_[p])‖ * p ^ k ≤ 1 := by
  obtain ⟨c, hc⟩ := ((h.rng _ _).1 ⟨s, rfl, rfl⟩).2
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨l, a, b, n⟩ := exp_log ex hp (u := χ s) (by
    rw [hc]; rcases h.big with r | ⟨r, r'⟩
    · simp [r]
    · rw [r']; exact (dvd_pow_self _ (by omega)).mul_right _)
  refine ⟨l, a, b, n, ?_⟩
  show ‖l‖ * _ ≤ _
  rw [n, hc]; rcases h.big with r | ⟨-, r⟩
  · simp [r]
  · rw [r, norm_mul, norm_pow, PadicInt.norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ this, one_pow, one_mul]; exact c.2
end
theorem uq0 (ex : PadicExponential) (dc : Decompletion₂) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
    {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩) {θ Θ b : E} (n1 : ‖θ‖ * p ^ 5 ≤ p ^ k) (n2 : ‖Θ‖ * p ^ 5 ≤ p ^ k) (f1 : ∀ s : G, s • θ = θ) (f2 : ∀ s : G, s • Θ = Θ)
    (q : ∀ s (l : ℤ_[p]), ‖l‖ < 1 → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ) * s • b = b * (exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ))) :
    (∀ s : G, s • b = b) ∧ Commute b θ ∧ (e ≠ 0 → Commute b Θ) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have sm : ∀ (a : ℚ_[p]) (x : E), ‖a‖ * p ^ k ≤ 1 → ‖x‖ * p ^ 5 ≤ p ^ k → ‖a • x‖ ≤ ((p : ℝ) ^ 5)⁻¹ := fun a x ha hx => by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (norm_smul_le a x) (by positivity)).trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hx (norm_nonneg a)).trans ha)
  have w : ((p : ℝ) ^ 5)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ p1.le (by omega))
  have key : ∀ (J : Subgroup G) [J.Normal] (s : G) (a : ℚ_[p]) (x : E), a ≠ 0 → ‖a‖ * p ^ k ≤ 1 → ‖x‖ * p ^ 5 ≤ p ^ k → (∀ s : G, s • x = x) → KernelImageSplittingBound nb s (FixedElements₂ J (Set.univ : Set E)) (p ^ 2) →
      (∀ t ∈ J, t • b = b) → exp (a • x) * s • b = b * exp (a • x) → Commute b x := fun J _ s a x a0 ha hx fx sl bJ eq => by
    have m := sm a x ha hx
    have fe : ∀ t : G, t • exp (a • x) = exp (a • x) := fun t => by rw [act_exp ex hp h.one h.iso t (m.trans w), act_smul h.iso, fx]
    have ne := (exp_norm ex hp h.one (m.trans w)).trans_le m
    have := (dc G E h.one h.iso (fixedSubringOfSubgroup E J) s _ ((p : ℝ) ^ 5)⁻¹ (isClosed_fixedRing_of_isometry h.iso J) (smul_mem_fxr_of_normal J s) sl (one_le_pow₀ p1.le)
      (by rw [← pow_mul, mul_inv_lt_iff₀ (by positivity), one_mul]; exact pow_lt_pow_right₀ p1 (by omega))).2 _ ⟨trivial, fun t _ => fe t⟩ _ ⟨trivial, fun t _ => fe t⟩ b ⟨trivial, bJ⟩ ne ne (fe s) (fe s) eq
    rw [this] at eq
    simpa [a0] using (exp_comm ex hp h.one (m.trans w) eq.symm).smul_right a⁻¹
  have q0 : ∀ s, χ s = 1 → exp ((κ s : ℚ_[p]) • θ) * s • b = b * exp ((κ s : ℚ_[p]) • θ) := fun s hs => by simpa using q s 0 (by simp) (by simp [hs])
  have := h.normal
  obtain ⟨t, t1, t2⟩ := (h.rng (p ^ k) 1).2 ⟨dvd_rfl, by simp⟩
  have t2 : χ t = 1 := Units.ext t2
  have c1 : Commute b θ := key H t _ θ (by rw [t1]; simp [(Fact.out : p.Prime).ne_zero]) (h.kn t) n1 f1 (h.s1 t t1 t2) (fun s hs => by simpa [((h.ker s).1 hs).1] using q0 s ((h.ker s).1 hs).2) (q0 t t2)
  have u1 := fun s => exp_unit ex hp h.one ((sm _ θ (h.kn s) n1).trans w)
  have b1 : ∀ s ∈ χ.ker, s • b = b := fun s hs => (u1 s).mul_left_cancel ((q0 s hs).trans (c1.smul_right _).exp_right.eq)
  by_cases e0 : e = 0
  · refine ⟨fun s => b1 s (Units.ext ?_), c1, fun n => absurd e0 n⟩
    simpa [e0, sub_eq_zero] using ((h.rng _ _).1 ⟨s, rfl, rfl⟩).2
  obtain ⟨g, g1, g2⟩ := (h.rng 0 (1 + e)).2 ⟨dvd_zero _, by simp⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := h.log ex hp g
  have c2 : Commute b Θ := key χ.ker g l Θ (fun z => e0 (by rw [g2, add_sub_cancel_left, PadicInt.coe_eq_zero.1 z, norm_zero] at l3; exact norm_eq_zero.1 l3.symm)) l4 n2 f2 (h.s2 g g1 g2) b1
    (by simpa [g1] using q g l l1 l2)
  refine ⟨fun s => ?_, c1, fun _ => c2⟩
  obtain ⟨l, l1, l2, -, l4⟩ := h.log ex hp s
  exact ((u1 s).mul (exp_unit ex hp h.one ((sm _ Θ l4 n2).trans w))).mul_left_cancel ((q s l l1 l2).trans ((c1.smul_right _).exp_right.mul_right (c2.smul_right _).exp_right).eq)
end ProPGrothendieck.SenTheoryCharts
