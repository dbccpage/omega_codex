import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem in_mem_of_ord_sub (V : Place k F) {x : F} {c : k} (hx : 0 ≤ ord V (x - algebraMap k F c)) :
    x ∈ V.1 := by
  have h1 := (mem_iff_ord V _).2 hx
  have := add_mem h1 (V.2.1 c)
  simpa using this

theorem in_ord_aeval_unit (V : Place k F) {x : F} {c : k} (hx : 0 < ord V (x - algebraMap k F c))
    {q : Polynomial k} (hq : q.eval c ≠ 0) :
    Polynomial.aeval x q ≠ 0 ∧ ord V (Polynomial.aeval x q) = 0 := by
  obtain ⟨r, hr⟩ : Polynomial.X - Polynomial.C c ∣ q - Polynomial.C (q.eval c) := by
    rw [Polynomial.dvd_iff_isRoot]; simp
  have he : Polynomial.aeval x q =
      algebraMap k F (q.eval c) + (x - algebraMap k F c) * Polynomial.aeval x r := by
    have : q = Polynomial.C (q.eval c) + (Polynomial.X - Polynomial.C c) * r := by rw [← hr]; ring
    conv_lhs => rw [this]
    simp
  have hc : algebraMap k F (q.eval c) ≠ 0 := (map_ne_zero _).2 hq
  have hx0 : x - algebraMap k F c ≠ 0 := by
    intro h; rw [h, ord_zero] at hx; exact lt_irrefl _ hx
  have hxV := in_mem_of_ord_sub V hx.le
  have h1 := ord_add_of_lt V hc (g := (x - algebraMap k F c) * Polynomial.aeval x r) (by
    rw [ord_const]
    by_cases h0 : (x - algebraMap k F c) * Polynomial.aeval x r = 0
    · exact Or.inl h0
    right
    have hr0 : Polynomial.aeval x r ≠ 0 := right_ne_zero_of_mul h0
    rw [ord_mul V hx0 hr0]
    have := (mem_iff_ord V _).1 (aeval_mem_place₉ V hxV r)
    linarith)
  rw [he]; exact ⟨h1.1, h1.2.trans (ord_const V _)⟩

theorem in_ord_aeval_root (V : Place k F) {x : F} {c : k} (hx : 0 < ord V (x - algebraMap k F c))
    (p : Polynomial k) (hp : p ≠ 0) : Polynomial.aeval x p ≠ 0 ∧
      ord V (Polynomial.aeval x p) = p.rootMultiplicity c * ord V (x - algebraMap k F c) := by
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  have hq0 : q.eval c ≠ 0 := fun h => hdvd (Polynomial.dvd_iff_isRoot.2 h)
  have hx0 : x - algebraMap k F c ≠ 0 := by
    intro h; rw [h, ord_zero] at hx; exact lt_irrefl _ hx
  obtain ⟨h1, h2⟩ := in_ord_aeval_unit V hx hq0
  have he : Polynomial.aeval x p =
      (x - algebraMap k F c) ^ p.rootMultiplicity c * Polynomial.aeval x q := by
    conv_lhs => rw [hq]
    simp
  rw [he]
  refine ⟨mul_ne_zero (pow_ne_zero _ hx0) h1, ?_⟩
  rw [ord_mul V (pow_ne_zero _ hx0) h1, ord_pow, h2, add_zero]

theorem in_ord_aeval_le (V : Place k F) {x : F} (hx : ord V x < 0) (p : Polynomial k) {m : ℕ}
    (hm : p.natDegree ≤ m) :
    Polynomial.aeval x p = 0 ∨ (m : ℤ) * ord V x ≤ ord V (Polynomial.aeval x p) := by
  rw [Polynomial.aeval_eq_sum_range]
  apply ord_sum_ge
  intro i hi
  by_cases hc : p.coeff i = 0
  · left; simp [hc]
  right
  rw [ord_smul V hc, ord_pow]
  have h1 : i ≤ m := by have := Finset.mem_range.1 hi; omega
  have h2 : (i : ℤ) ≤ m := by exact_mod_cast h1
  nlinarith

theorem in_ord_aeval_pole (V : Place k F) {x : F} (hx : ord V x < 0) (p : Polynomial k) (hp : p ≠ 0) :
    Polynomial.aeval x p ≠ 0 ∧ ord V (Polynomial.aeval x p) = p.natDegree * ord V x := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [ord_zero] at hx; exact lt_irrefl _ hx
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 hd
    have ha0 : a ≠ 0 := by rintro rfl; apply hp; rw [← ha]; simp
    rw [← ha]
    simp only [Polynomial.natDegree_C, Polynomial.aeval_C, Nat.cast_zero, zero_mul]
    exact ⟨(map_ne_zero _).2 ha0, ord_const V a⟩
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  have he : Polynomial.aeval x p =
      algebraMap k F p.leadingCoeff * x ^ p.natDegree + Polynomial.aeval x p.eraseLead := by
    have h5 := congrArg (Polynomial.aeval x) (Polynomial.eraseLead_add_C_mul_X_pow p)
    rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] at h5
    rw [← h5]; ring
  have ht : algebraMap k F p.leadingCoeff * x ^ p.natDegree ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).2 hlc) (pow_ne_zero _ hx0)
  have hord : ord V (algebraMap k F p.leadingCoeff * x ^ p.natDegree) = p.natDegree * ord V x := by
    rw [ord_mul V ((map_ne_zero _).2 hlc) (pow_ne_zero _ hx0), ord_const, ord_pow, zero_add]
  have h2 := in_ord_aeval_le V hx p.eraseLead (Polynomial.eraseLead_natDegree_le p)
  have h3 := ord_add_of_lt V ht (g := Polynomial.aeval x p.eraseLead) (by
    rcases h2 with h2 | h2
    · exact Or.inl h2
    right; rw [hord]
    have h4 : ((p.natDegree - 1 : ℕ) : ℤ) = p.natDegree - 1 := by omega
    rw [h4] at h2; nlinarith)
  rw [he]; exact ⟨h3.1, h3.2.trans hord⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
