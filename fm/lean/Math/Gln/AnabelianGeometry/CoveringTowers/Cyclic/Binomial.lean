import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Binomial

open Polynomial

variable {S R : Type} [CommRing S] [CommRing R] {p m : ℕ}

theorem eq_of_newton [IsDomain R] [CharZero R] (hp : 0 < p) {c t : ℕ → R} {y : R} (h0 : c 0 = 1)
    (hc : ∀ k : ℕ, (k + 1 : R) * c (k + 1) = -∑ i ∈ Finset.range (k + 1), c i * t (k - i + 1))
    (ht : ∀ k, t (k + 1) = if p ∣ k + 1 then p * y ^ (k + 1) else 0) (k : ℕ) :
    c k = (if k = 0 then 1 else 0) - if k = p then y ^ p else 0 := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  rcases k with _ | k
  · simp [h0, hp.ne]
  refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
  rw [hc, Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]]
  simp only [sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  rcases lt_trichotomy p (k + 1) with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)
    have : p ∣ p + d + 1 ↔ p ∣ d + 1 := by rw [add_assoc, Nat.dvd_add_self_left]
    by_cases hd : p ∣ d + 1 <;> simp [ht, this, hd, h.ne']
    ring
  · simp [ht]
  · simp [ht, h.ne, h.not_gt, Nat.not_dvd_of_pos_of_lt k.succ_pos h]

theorem exists_charpoly [IsNoetherianRing S] [IsIntegrallyClosed S] [CharZero S] [IsDomain R]
    [CharZero R] {Ω : Type} [Field Ω] {i : S →+* Ω} (hi : Function.Injective i) (j : S →+* R) {n : ℕ}
    (hp : 0 < p) (hn : p ≤ n) {A : Matrix (Fin n) (Fin n) Ω} {t : ℕ → S} {y : R}
    (hA : ∀ k, (A ^ k).trace = i (t k))
    (ht : ∀ k, j (t (k + 1)) = if p ∣ k + 1 then p * y ^ (k + 1) else 0) :
    ∃ F : S[X], F.map i = A.charpoly ∧ F.map j = X ^ (n - p) * (X ^ p - C (y ^ p)) := by
  obtain ⟨F, -, -, hF⟩ := Charpoly.exists_map_eq hi (A := A) fun k => ⟨t k, (hA k).symm⟩
  have hc (k) : A.charpolyRev.coeff k = i (F.coeff (revAt n k)) := by
    rw [← coeff_map, hF, Charpoly.coeff_charpoly, Fintype.card_fin, revAt_invol]
  have h0 : F.coeff (revAt n 0) = 1 := hi (by rw [← hc, Charpoly.coeff_charpolyRev_zero, map_one])
  have hN (k : ℕ) : (k + 1 : S) * F.coeff (revAt n (k + 1)) =
      -∑ l ∈ Finset.range (k + 1), F.coeff (revAt n l) * t (k - l + 1) :=
    hi (by simpa [hc, hA] using Charpoly.newton A k)
  have key := eq_of_newton hp (c := fun k => j (F.coeff (revAt n k))) (t := fun k => j (t k))
    (by simp only [h0, map_one]) (fun k => by simpa using congrArg j (hN k)) ht
  refine ⟨F, hF, Polynomial.ext fun k => ?_⟩
  have hk (l) (hl : l ≤ n) : revAt n k = l ↔ k = n - l := by
    rw [← revAt_le hl]
    constructor <;> rintro rfl <;> rw [revAt_invol]
  rw [mul_sub, ← pow_add, Nat.sub_add_cancel hn, coeff_sub, mul_comm, coeff_C_mul_X_pow]
  simpa [hk 0 n.zero_le, hk p hn] using key (revAt n k)

theorem eval₂_eq {k : Type} [CommRing k] {j : S →+* R} {φ : S →+* k} (hφ : ∀ a, j a = 0 → φ a = 0)
    {F : S[X]} {w : S} (hF : F.map j = X ^ m * (X ^ p - C (j w))) (x : k) :
    F.eval₂ φ x = x ^ m * (x ^ p - φ w) := by
  have h : (F - X ^ m * (X ^ p - C w)).map j = 0 := by simp [hF]
  have h' : (F - X ^ m * (X ^ p - C w)).map φ = 0 := Polynomial.ext fun i => by
    rw [coeff_map, hφ _ (by rw [← coeff_map, h, coeff_zero]), coeff_zero]
  simpa [sub_eq_zero, eval_map] using congrArg (eval x) h'

theorem eval₂_derivative {j : S →+* R} {F : S[X]} {y : R}
    (hF : F.map j = X ^ m * (X ^ p - C (y ^ p))) :
    (derivative F).eval₂ j y = p * y ^ (m + (p - 1)) := by
  rw [← eval_map, ← derivative_map, hF, derivative_mul, derivative_sub, derivative_C]
  simp [derivative_X_pow]
  ring

variable [Fact p.Prime] {q : Ideal R} [q.IsPrime]

theorem root_unique {j : S →+* R} {F : S[X]} {w : S} {y : R} (hp : (p : R) ∈ q) (hw : j w = y ^ p)
    (hF : F.map j = X ^ m * (X ^ p - C (y ^ p))) (k : Type) [CommRing k] [IsDomain k] (φ : S →+* k)
    (hφ : RingHom.ker φ = q.comap j) (x x' : k) (hx : x ≠ 0) (hx' : x' ≠ 0) (h : F.eval₂ φ x = 0)
    (h' : F.eval₂ φ x' = 0) : x = x' ∧ ∀ P : S[X], P.eval₂ φ x = 0 → P.eval₂ j y ∈ q := by
  have hφ' (a) : φ a = 0 ↔ j a ∈ q := SetLike.ext_iff.1 hφ a
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa [hp] using hφ' p)
  have : CharP (R ⧸ q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
  have hroot {x : k} (hx : x ≠ 0) (h : F.eval₂ φ x = 0) : x ^ p = φ w := by
    rw [eval₂_eq (j := j) (fun a ha => by simp [hφ', ha]) (hw ▸ hF)] at h
    simpa [hx, sub_eq_zero] using h
  refine ⟨frobenius_inj k p ((hroot hx h).trans (hroot hx' h').symm), fun P hP => ?_⟩
  have key {k : Type} [CommRing k] [CharP k p] (φ : S →+* k) {x : k} (h : x ^ p = φ w) :
      P.eval₂ φ x ^ p = φ (∑ i ∈ P.support, P.coeff i ^ p * w ^ i) := by
    simp only [eval₂_eq_sum, sum_def, sum_pow_char, map_sum, map_mul, map_pow, ← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ‹q.IsPrime›.mem_of_pow_mem p (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_pow, hom_eval₂, key _ (by simp [hw]), RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← hφ', ← key φ (hroot hx h), hP, zero_pow (NeZero.ne p)]

theorem mem_of_mul_mem_sq [IsDomain R] [CharZero R] (ψ : R →+* R) (hψ : ∀ a, (p : R) ∣ ψ a - a ^ p)
    (hp : (p : R) ∈ q) {c : R} (h : p * c ∈ q ^ 2) : c ∈ q := by
  have hprime : p.Prime := Fact.out
  choose δ hδ using hψ
  have key (a) (ha : a ∈ q * q) : a ∈ q ∧ ∃ d ∈ q, ψ a = a ^ p + p * d := by
    refine Submodule.mul_induction_on ha (fun a ha b hb => ⟨q.mul_mem_left _ hb, ?_⟩) ?_
    · refine ⟨δ b * a ^ p + δ a * b ^ p + δ a * δ b * p, q.add_mem (q.add_mem
        (q.mul_mem_left _ (q.pow_mem_of_mem ha _ hprime.pos))
        (q.mul_mem_left _ (q.pow_mem_of_mem hb _ hprime.pos))) (q.mul_mem_left _ hp), ?_⟩
      rw [map_mul, eq_add_of_sub_eq (hδ a), eq_add_of_sub_eq (hδ b)]
      ring
    · rintro a b ⟨ha, d, hd, h⟩ ⟨hb, d', hd', h'⟩
      obtain ⟨e, he⟩ := exists_add_pow_prime_eq hprime a b
      refine ⟨q.add_mem ha hb, d + d' - e * a * b,
        q.sub_mem (q.add_mem hd hd') (q.mul_mem_left _ hb), ?_⟩
      rw [map_add, h, h', he]
      ring
  obtain ⟨-, d, hd, h⟩ := key _ (sq q ▸ h)
  obtain ⟨e, he⟩ := pow_dvd_pow (p : R) hprime.two_le
  rw [map_mul, map_natCast, mul_pow, he] at h
  have : c ^ p = d + (e * c ^ p - δ c) * p :=
    mul_left_cancel₀ (NeZero.ne (p : R)) (by linear_combination h - p * hδ c)
  exact ‹q.IsPrime›.mem_of_pow_mem p (this ▸ q.add_mem hd (q.mul_mem_left _ hp))

omit [Fact p.Prime] in
theorem independent {A : Type} [CommRing A] [Algebra A S] {j : S →+* R} {F : S[X]} {w : S} {y : R}
    (hp : (p : R) ∈ q) (hsq : ∀ c : R, p * c ∈ q ^ 2 → c ∈ q) (hy : y ∉ q) (hw : j w = y ^ p)
    (hF : F.map j = X ^ m * (X ^ p - C (y ^ p))) (δ : Derivation A S S)
    (hδ : ∀ a, j a = 0 → j (δ a) = 0) (hδw : j (δ w) ∉ q) (b c : S[X])
    (h : b * F + c * derivative F ∈ q.comap (eval₂RingHom j y) ^ 2) :
    b.eval₂ j y ∈ q ∧ c.eval₂ j y ∈ q := by
  have hq : q.IsPrime := inferInstance
  have hpow (k : ℕ) : y ^ k ∉ q := fun h => hy (hq.mem_of_pow_mem k h)
  have hF0 : F.eval₂ j y = 0 := by simp [← eval_map, hF]
  have hc : c.eval₂ j y ∈ q := by
    refine (hq.mem_or_mem (hsq _ ?_)).resolve_right (hpow (m + (p - 1)))
    simpa [hF0, eval₂_derivative hF, mul_left_comm] using Ideal.le_comap_pow _ 2 h
  rw [sq, Ideal.add_mem_iff_left _ (Ideal.mul_mem_mul (I := q.comap (eval₂RingHom j y)) hc
    (by simpa [eval₂_derivative hF] using q.mul_mem_right _ hp))] at h
  let θ : S →+* DualNumber R :=
    { toFun a := .inl (j a) + .inr (j (δ a))
      map_one' := by simp
      map_zero' := by simp
      map_add' a b := by ext <;> simp
      map_mul' a b := by ext <;> simp [mul_comm] }
  have hθ (a) : θ a = .inl (j a) + .inr (j (δ a)) := rfl
  have hfst (P : S[X]) : (P.eval₂ θ (.inl y)).fst = P.eval₂ j y := by
    simp [eval₂_eq_sum, sum_def, TrivSqZeroExt.fst_sum, hθ]
  have hsnd : ((b * F).eval₂ θ (.inl y)).snd ∈ q := by
    refine Submodule.mul_induction_on h (fun P hP P' hP' => ?_) fun P P' hP hP' => ?_
    · rw [eval₂_mul, DualNumber.snd_mul, hfst, hfst]
      exact q.add_mem (q.mul_mem_right _ hP) (q.mul_mem_left _ hP')
    · simpa using q.add_mem hP hP'
  rw [eval₂_mul, eval₂_eq (j := j) (F := F) (fun a ha => by simp [hθ, ha, hδ a ha]) (hw ▸ hF)] at hsnd
  exact ⟨by simpa [hfst, hθ, hw, hq.mul_mem_iff_mem_or_mem, hpow, hδw] using hsnd, hc⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Binomial
