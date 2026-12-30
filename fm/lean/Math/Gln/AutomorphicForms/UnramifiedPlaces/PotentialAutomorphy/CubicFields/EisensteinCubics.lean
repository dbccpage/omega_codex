import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CubicFields.DegreeOnePlaces

open NumberField IsDedekindDomain Polynomial Filter

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields

def cu (n : ℤ) : ℤ[X] := X ^ 3 - C (3 * n) * X - C (2 * n)
def qd (d : ℤ) : ℤ[X] := X ^ 2 - C d

theorem eisensteinCubic_monic (n : ℤ) : (cu n).Monic := by
  unfold cu
  monicity!
theorem eisensteinCubic_natDegree (n : ℤ) : (cu n).natDegree = 3 := by
  unfold cu
  compute_degree!
theorem pureQuadratic_monic (d : ℤ) : (qd d).Monic := monic_X_pow_sub_C d two_ne_zero
theorem pureQuadratic_natDegree (d : ℤ) : (qd d).natDegree = 2 := natDegree_X_pow_sub_C
theorem aeval_cubic {S : Type} [CommRing S] (n : ℤ) (x : S) : aeval x (cu n) = x ^ 3 - 3 * n * x - 2 * n := by
  simp only [cu, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_intCast, map_intCast, Int.cast_ofNat, map_ofNat]
theorem aeval_pureQuadratic_eq_sq_sub {S : Type} [CommRing S] (d : ℤ) (x : S) : aeval x (qd d) = x ^ 2 - d := by
  simp only [qd, map_sub, map_pow, aeval_X, aeval_C, eq_intCast, map_intCast]

section
variable {κ : Type} [Field κ]

theorem exists_t {n x : κ} (h2 : (2 : κ) ≠ 0) (n0 : n ≠ 0) (n1 : n - 1 ≠ 0) (h : x ^ 3 - 3 * n * x - 2 * n = 0) :
    x ^ 2 - n ≠ 0 ∧ ∃ t ≠ 0, t ^ 2 * (n - 1) = 4 * n - x ^ 2 := by
  have e : (4 * n - x ^ 2) * (x ^ 2 - n) ^ 2 = (2 * n) ^ 2 * (n - 1) := by linear_combination (-(x ^ 3 - 3 * n * x + 2 * n)) * h
  have z : x ^ 2 - n ≠ 0 := fun z => mul_ne_zero (pow_ne_zero 2 (mul_ne_zero h2 n0)) n1 (by rw [← e, z]; ring)
  refine ⟨z, 2 * n / (x ^ 2 - n), div_ne_zero (mul_ne_zero h2 n0) z, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 z), e]

theorem numRoots_quadratic_sq {d : ℤ} (h2 : (2 : κ) ≠ 0) (d0 : (d : κ) ≠ 0) : nr (qd d) κ ^ 2 = 2 * nr (qd d) κ := by
  rcases isEmpty_or_nonempty {x : κ // aeval x (qd d) = 0} with e | ⟨⟨s, hs⟩⟩
  · simp [nr]
  have h := hs
  rw [aeval_pureQuadratic_eq_sq_sub] at h
  have c : nr (qd d) κ = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨⟨s, hs⟩, ⟨-s, by rw [aeval_pureQuadratic_eq_sq_sub, neg_sq, h]⟩, fun e => ?_, Set.eq_univ_of_forall fun ⟨y, hy⟩ => ?_⟩
    · have e' : s = -s := congrArg Subtype.val e
      have z : s = 0 := (mul_eq_zero.1 (show 2 * s = 0 by linear_combination e')).resolve_left h2
      exact d0 (by linear_combination -h + s * z)
    · have hy' := hy
      rw [aeval_pureQuadratic_eq_sq_sub] at hy'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show y ^ 2 = s ^ 2 by linear_combination hy' - h) with e | e
      · exact .inl (Subtype.ext e)
      · exact .inr (Subtype.ext e)
  rw [c, sq]

theorem numRoots_cubic_sq [Finite κ] {n : ℤ} (h2 : (2 : κ) ≠ 0) (h3 : (3 : κ) ≠ 0) (n0 : (n : κ) ≠ 0) (n1 : (n : κ) - 1 ≠ 0) :
    nr (cu n) κ ^ 2 = nr (cu n) κ + nr (cu n) κ * nr (qd (3 * (n - 1))) κ := by
  rcases isEmpty_or_nonempty {x : κ // aeval x (cu n) = 0} with e | ⟨⟨x, hx⟩⟩
  · simp [nr]
  have h := hx
  rw [aeval_cubic] at h
  obtain ⟨z, t, t0, ht⟩ := exists_t h2 n0 n1 h
  obtain ⟨u, hu⟩ : ∃ u : κ, 2 * u = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have q : ∀ s : κ, aeval s (qd (3 * (n - 1))) = 0 ↔ s ^ 2 = 3 * (n - 1) := fun s => by
    rw [aeval_pureQuadratic_eq_sq_sub, sub_eq_zero]
    push_cast
    rfl
  have r : ∀ s : κ, s ^ 2 = 3 * (n - 1) → (u * (t * s - x)) ^ 2 + x * (u * (t * s - x)) + x ^ 2 - 3 * n = 0 := fun s hs => by
    refine mul_left_cancel₀ (pow_ne_zero 2 h2) ?_
    linear_combination ((2 * u + 1) * (t * s - x) ^ 2 + 2 * x * (t * s - x)) * hu + t ^ 2 * hs + 3 * ht
  have ne : ∀ s : κ, s ^ 2 = 3 * (n - 1) → u * (t * s - x) ≠ x := fun s hs e => by
    have := r s hs
    rw [e] at this
    exact mul_ne_zero h3 z (by linear_combination this)
  have c : nr (qd (3 * (n - 1))) κ + 1 = nr (cu n) κ := by
    rw [nr, ← Finite.card_option]
    refine Nat.card_congr (Equiv.ofBijective (fun o => o.elim ⟨x, hx⟩ fun s => ⟨u * (t * s.1 - x), ?_⟩) ⟨?_, fun ⟨y, hy⟩ => ?_⟩)
    · rw [aeval_cubic]
      linear_combination (u * (t * s.1 - x) - x) * r s.1 ((q _).1 s.2) + h
    · rintro (_ | s) (_ | s') e
      · rfl
      · exact (ne s'.1 ((q _).1 s'.2) (congrArg Subtype.val e).symm).elim
      · exact (ne s.1 ((q _).1 s.2) (congrArg Subtype.val e)).elim
      · have e' : u * (t * s.1 - x) = u * (t * s'.1 - x) := congrArg Subtype.val e
        exact congrArg some (Subtype.ext (mul_left_cancel₀ t0 (sub_left_injective (mul_left_cancel₀ u0 e'))))
    · by_cases e : y = x
      · exact ⟨none, Subtype.ext e.symm⟩
      have hy' := hy
      rw [aeval_cubic] at hy'
      have w : y ^ 2 + x * y + x ^ 2 - 3 * n = 0 := mul_left_cancel₀ (sub_ne_zero.2 e) (by linear_combination hy' - h)
      refine ⟨some ⟨(2 * y + x) / t, (q _).2 ?_⟩, Subtype.ext ?_⟩
      · rw [div_pow, div_eq_iff (pow_ne_zero 2 t0)]
        linear_combination 4 * w - 3 * ht
      · show u * (t * ((2 * y + x) / t) - x) = y
        rw [mul_div_cancel₀ _ t0]
        linear_combination y * hu
  rw [← c]
  ring
end

def Free (F : Type) [Field F] (n : ℤ) : Prop := (∀ x : F, aeval x (cu n) ≠ 0) ∧ ∀ s : F, aeval s (qd (3 * (n - 1))) ≠ 0

theorem Free.of {F M : Type} [Field F] [Field M] (f : F →+* M) {n : ℤ} (h : Free M n) : Free F n :=
  ⟨fun x e => h.1 (f x) (by simpa [aeval_cubic, map_ofNat] using congrArg f e), fun x e => h.2 (f x) (by simpa [aeval_pureQuadratic_eq_sq_sub, map_ofNat] using congrArg f e)⟩

theorem Free.ne {F : Type} [Field F] {n : ℤ} (h : Free F n) : n ≠ 0 ∧ n - 1 ≠ 0 :=
  ⟨fun e => h.1 0 (by simp [aeval_cubic, e]), fun e => h.2 0 (by simp [aeval_pureQuadratic_eq_sq_sub, e])⟩

theorem unram (F : Type) [Field F] [NumberField F] {p : ℤ} (hp : Prime p) (h : ¬ p ∣ discr F) :
    ∃ P : Ideal (𝓞 F), P.IsPrime ∧ (p : 𝓞 F) ∈ P ∧ (p : 𝓞 F) ∉ P ^ 2 := by
  have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  obtain ⟨P, m, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {p}) (S := 𝓞 F)
  have u := (not_dvd_discr_iff_forall_liesOver F (𝓞 F) hp).1 h P m o
  have le : (Ideal.span {p}).map (algebraMap ℤ (𝓞 F)) ≤ P := Ideal.map_le_of_le_comap o.over.le
  have e := Ideal.ramificationIdx_eq_one P ℤ
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {p}) P (by simpa using hp.ne_zero), ← not_ne_iff, Ideal.ramificationIdx'_ne_one_iff le] at e
  simp only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, eq_intCast] at le e
  exact ⟨P, m.isPrime, le, e⟩

theorem eis {O : Type} [CommRing O] {P : Ideal O} (hP : P.IsPrime) {p c a : ℤ} (h1 : (p : O) ∈ P) (h2 : (p : O) ∉ P ^ 2) (co : IsCoprime c p)
    {x y : O} {e : ℕ} (h : x ^ (e + 2) = (p + p ^ 2 * a) * (c + x * y)) : False := by
  obtain ⟨u, v, huv⟩ := co
  have huv' : (u : O) * c + v * p = 1 := by exact_mod_cast congrArg (Int.cast (R := O)) huv
  have hx : x ∈ P := hP.mem_of_pow_mem (e + 2) (by
    rw [h, show ((p : O) + p ^ 2 * a) * (c + x * y) = (1 + p * a) * (c + x * y) * p by ring]
    exact P.mul_mem_left _ h1)
  have E : (p : O) = u * x ^ e * (x * x) + -(u * y) * (p * x) + (v - u * a * (c + x * y)) * (p * p) := by
    linear_combination (-u) * h - p * huv'
  refine h2 ?_
  rw [E, sq]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hx)) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h1 hx)))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h1 h1))

theorem int_root {F : Type} [Field F] {g : ℤ[X]} (mo : g.Monic) {α : F} (hα : aeval α g = 0) : ∃ a : 𝓞 F, aeval a g = 0 := by
  let a : 𝓞 F := ⟨α, g, mo, hα⟩
  exact ⟨a, RingOfIntegers.coe_injective (by rw [← aeval_algebraMap_apply, map_zero]; exact hα)⟩

theorem exists_free {D : ℤ} (D0 : D ≠ 0) : ∃ n, ∀ (F : Type) [Field F] [NumberField F], discr F ∣ D → Free F n := by
  obtain ⟨p, lp, hp⟩ := Nat.exists_infinite_primes (D.natAbs + 4)
  obtain ⟨q, lq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have co : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → IsCoprime (a : ℤ) (b : ℤ) := fun a b ha hb h =>
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes ha hb).2 h)
  have nd : ∀ a : ℕ, D.natAbs < a → ¬ (a : ℤ) ∣ D := fun a l d =>
    absurd (Nat.le_of_dvd (Int.natAbs_pos.2 D0) (Int.natCast_dvd.1 d)) (by omega)
  obtain ⟨u, v, huv⟩ : IsCoprime ((p : ℤ) ^ 2) ((q : ℤ) ^ 2) := (co p q hp hq (by omega)).pow
  obtain ⟨n, a, b, ha, hb⟩ : ∃ n a b : ℤ, n = p + p ^ 2 * a ∧ n - 1 = q + q ^ 2 * b :=
    ⟨p * v * q ^ 2 + (1 + q) * u * p ^ 2, (1 + q - p) * u, (p - 1 - q) * v, by linear_combination p * huv, by linear_combination (1 + q) * huv⟩
  refine ⟨n, fun F _ _ hF => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨P, hP, h1, h2⟩ := unram F (Nat.prime_iff_prime_int.1 hp) fun d => nd p (by omega) (d.trans hF)
    obtain ⟨y, hy⟩ := int_root (eisensteinCubic_monic n) hx
    rw [aeval_cubic, ha] at hy
    refine eis hP (a := a) h1 h2 (co 2 p Nat.prime_two hp (by omega)) (x := y) (y := 3) (e := 1) ?_
    push_cast at hy ⊢
    linear_combination hy
  · obtain ⟨P, hP, h1, h2⟩ := unram F (Nat.prime_iff_prime_int.1 hq) fun d => nd q (by omega) (d.trans hF)
    obtain ⟨y, hy⟩ := int_root (pureQuadratic_monic _) hx
    rw [aeval_pureQuadratic_eq_sq_sub, hb] at hy
    refine eis hP (a := b) h1 h2 (co 3 q Nat.prime_three hq (by omega)) (x := y) (y := 0) (e := 0) ?_
    push_cast at hy ⊢
    linear_combination hy

end UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields
