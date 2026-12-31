import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Function
section
variable {l : ℕ} {Ω : Type} [Field Ω] {g : Ω ≃+* Ω}
theorem iterateFixesPowerRoots_zero : IterateFixesPowerRoots l g 0 := ⟨1, one_pos, fun n b h => by rw [eq_zero_of_pow_eq_zero h]; exact map_zero g⟩
theorem exists_rootOfUnity_iterate_eq_pow_mul (cy : FixesPowerRootsOfUnity l g) {k n : ℕ} {b : Ω} (b0 : b ≠ 0) (h : g^[k] (b ^ l ^ n) = b ^ l ^ n) : ∃ ζ : Ω, ζ ^ l ^ n = 1 ∧ ∀ j, g^[k * j] b = ζ ^ j * b := by
  have z : (g^[k] b / b) ^ l ^ n = 1 := by rw [div_pow, ← iterate_map_pow, h, div_self (pow_ne_zero _ b0)]
  refine ⟨_, z, fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [mul_add_one, add_comm, iterate_add_apply, ih, iterate_map_mul, iterate_map_pow, iterate_fixed (cy n _ z), pow_succ, mul_assoc, div_mul_cancel₀ _ b0]
theorem hy_iterate_iff {m : ℕ} (hm : 0 < m) (a : Ω) : IterateFixesPowerRoots l g^[m] a ↔ IterateFixesPowerRoots l g a :=
  ⟨fun ⟨k, h, e⟩ => ⟨m * k, mul_pos hm h, fun n b o => iterate_mul g m k ▸ e n b o⟩, fun ⟨k, h, e⟩ => ⟨k, h, fun n b o => IsPeriodicPt.iterate (e n b o) m⟩⟩
variable [IsAlgClosed Ω] [hl : Fact l.Prime]
theorem exists_pow_prime_pow_eq (a : Ω) (n : ℕ) : ∃ b, b ^ l ^ n = a := IsAlgClosed.exists_pow_nat_eq a (pow_pos hl.out.pos n)
theorem iterateFixesPowerRoots_div {a b : Ω} (ha : IterateFixesPowerRoots l g a) (hb : IterateFixesPowerRoots l g b) : IterateFixesPowerRoots l g (a / b) := by
  obtain rfl | b0 := eq_or_ne b 0
  · rw [div_zero]; exact iterateFixesPowerRoots_zero
  obtain ⟨j, hj, ha⟩ := ha
  obtain ⟨k, hk, hb⟩ := hb
  refine ⟨j * k, mul_pos hj hk, fun n c e => ?_⟩
  obtain ⟨d, rfl⟩ := exists_pow_prime_pow_eq (l := l) b n
  have h1 : _ = _ := IsPeriodicPt.mul_const (ha n (c * d) (by rw [mul_pow, e, div_mul_cancel₀ _ b0])) k
  have h2 : _ = _ := IsPeriodicPt.const_mul (hb n d rfl) j
  rw [iterate_map_mul, h2] at h1
  exact mul_right_cancel₀ (fun o => b0 (by rw [o, zero_pow (pow_pos hl.out.pos n).ne'])) h1
theorem hy_pow (fo : HasFiniteOrbits g) (cy : FixesPowerRootsOfUnity l g) {m : ℕ} (hm : 0 < m) (a : Ω) : IterateFixesPowerRoots l g (a ^ m) ↔ IterateFixesPowerRoots l g a := by
  obtain rfl | a0 := eq_or_ne a 0
  · rw [zero_pow hm.ne']
  have nz : ∀ n c, c ^ l ^ n = a → c ≠ 0 := fun n c e o => a0 (by rw [← e, o, zero_pow (pow_pos hl.out.pos n).ne'])
  refine ⟨fun ⟨k, hk, h⟩ => ?_, fun ⟨k, hk, h⟩ => ⟨k, hk, fun n b e => ?_⟩⟩
  · obtain ⟨j, hj, f⟩ := fo a
    refine ⟨k * j * m, by positivity, fun n b e => ?_⟩
    obtain ⟨ζ, -, z⟩ := exists_rootOfUnity_iterate_eq_pow_mul cy (k := k * j) (n := n) (nz n b e) (e ▸ IsPeriodicPt.const_mul f k)
    have h1 : _ = _ := IsPeriodicPt.mul_const (h n (b ^ m) (by rw [pow_right_comm, e])) j
    have h2 := z 1
    rw [mul_one, pow_one] at h2
    rw [iterate_map_pow, h2, mul_pow, mul_eq_right₀ (pow_ne_zero _ (nz n b e))] at h1
    rw [z, h1, one_mul]
  · obtain ⟨c, f⟩ := exists_pow_prime_pow_eq (l := l) a n
    have := iterate_fixed (cy n (b / c ^ m) (by rw [div_pow, pow_right_comm, e, f, div_self (pow_ne_zero _ a0)])) k
    rw [← div_mul_cancel₀ b (pow_ne_zero m (nz n c f)), iterate_map_mul, this, iterate_map_pow, h n c f]
theorem fixes_root_of_iterateFixesPowerRoots (cy : FixesPowerRootsOfUnity l g) {a : Ω} (f : g a = a) (h : IterateFixesPowerRoots l g a) (n : ℕ) (b : Ω) (e : b ^ l ^ n = a) : g b = b := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' l hl.out.one_lt.ne'
  obtain ⟨c, rfl⟩ := exists_pow_prime_pow_eq (l := l) b s
  obtain rfl | c0 := eq_or_ne c 0
  · rw [map_pow, map_zero]
  rw [← pow_mul, ← pow_add] at e
  obtain ⟨ζ, y, z⟩ := exists_rootOfUnity_iterate_eq_pow_mul cy (k := 1) (n := s + n) c0 (e ▸ f)
  have h1 := z (l ^ s * u)
  rw [one_mul, h _ c e, eq_comm, mul_eq_right₀ c0, pow_mul] at h1
  rw [pow_add, pow_mul] at y
  have h2 := pow_gcd_eq_one.2 ⟨y, h1⟩
  rw [((hl.out.coprime_iff_not_dvd.2 hu).pow_left n).gcd_eq_one, pow_one] at h2
  rw [map_pow, show g c = _ from z 1, pow_one, mul_pow, h2, one_mul]
end
theorem rootFixingSubgroupProperties_holds : RootFixingSubgroupProperties := by
  intro l _ Ω _ _ _ g _ fo cy a
  classical
  refine ⟨fun b => iterateFixesPowerRoots_div, fun m hm => ⟨hy_pow fo cy hm a, hy_iterate_iff hm a⟩, fixes_root_of_iterateFixesPowerRoots cy, fun h N m hm => ?_⟩
  obtain ⟨c, rfl⟩ := exists_pow_prime_pow_eq (l := l) a N
  obtain ⟨r, hr, f⟩ := fo c
  have H : ∃ n, ∃ b, b ^ l ^ n = c ∧ g^[m * r] b ≠ b := by
    by_contra! o
    exact h ((hy_pow fo cy (pow_pos (Fact.out : l.Prime).pos N) c).2 ⟨_, mul_pos hm hr, o⟩)
  obtain ⟨b, e, o⟩ := Nat.find_spec H
  have mn := @Nat.find_min _ _ H
  generalize Nat.find H = n at e mn
  refine ⟨n + N, by omega, r, hr, b, by rw [pow_add, pow_mul, e], by_contra fun q => ?_, o⟩
  cases n with
  | zero => rw [pow_zero, pow_one] at e; exact o (e ▸ IsPeriodicPt.const_mul f m)
  | succ n => exact mn n.lt_succ_self ⟨_, by rw [← pow_mul, ← pow_succ', e], q⟩
end ProPGrothendieck.Birational₂
