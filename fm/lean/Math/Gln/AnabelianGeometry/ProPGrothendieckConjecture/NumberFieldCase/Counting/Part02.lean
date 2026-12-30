import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part04

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset Polynomial
section
variable {R : Type} [CommRing R] [IsDomain R] {l : ℕ} [hl : Fact l.Prime] {ζ : R} (z : IsPrimitiveRoot ζ l)
include z
theorem sub_one_pow_mul_prod_geom_sum (t : R) : (ζ - 1) ^ l * ∏ j ∈ range l, (t - ∑ i ∈ range j, ζ ^ i) = (1 + (ζ - 1) * t) ^ l - 1 := by
  have := congrArg (eval (1 + (ζ - 1) * t)) (X_pow_sub_C_eq_prod z hl.out.pos (one_pow l))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at this
  rw [this, ← card_range l, ← prod_const, card_range, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [mul_sub, mul_geom_sum]; ring
theorem exists_mul_sub_one_eq_sub_one_pow_mul : ∃ b, (l : R) * (ζ - 1) = (ζ - 1) ^ l * b ∧ ∃ b', (l : R) = (ζ - 1) * b' := by
  obtain ⟨b, -, e⟩ := z.self_sub_one_pow_dvd_order (Nat.sub_one_lt hl.out.ne_zero)
  obtain ⟨b', -, e'⟩ := z.self_sub_one_pow_dvd_order hl.out.one_lt
  exact ⟨b, by rw [e, mul_assoc, ← pow_succ, Nat.sub_one_add_one hl.out.ne_zero, mul_comm], b', by rw [e', pow_one, mul_comm]⟩
omit [IsDomain R] in
theorem root_of_unity_sub_one_mem_prime {w : Ideal R} (m : w.IsPrime) (o : (l : R) ∈ w) : ζ - 1 ∈ w := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hl.out (ζ - 1) 1
  rw [sub_add_cancel, z.pow_eq_one, one_pow] at e
  exact m.mem_of_pow_mem l (by rw [show (ζ - 1) ^ l = -(l * (ζ - 1) * 1 * r) by linear_combination -e]; simpa [mul_assoc] using w.mul_mem_right _ o)
omit [IsDomain R] in
theorem dvd_of_geom_sum_mem_prime {w : Ideal R} (m : w.IsPrime) (o : (l : R) ∈ w) {j : ℕ} (h : ∑ i ∈ range j, ζ ^ i ∈ w) : l ∣ j := by_contra fun n => by
  have : ∑ i ∈ range j, (ζ ^ i - 1) ∈ w := sum_mem fun i _ => w.mem_of_dvd (sub_one_dvd_pow_sub_one ζ i) (root_of_unity_sub_one_mem_prime z m o)
  have := w.sub_mem h this
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_one, sub_sub_cancel] at this
  obtain ⟨a, b, q⟩ := Nat.Coprime.cast (R := R) (hl.out.coprime_iff_not_dvd.2 n)
  exact m.ne_top ((Ideal.eq_top_iff_one _).2 (q ▸ w.add_mem (w.mul_mem_left _ o) (w.mul_mem_left _ this)))
theorem exists_eq_one_add_mul_of_cube_dvd_pow_sub_one [IsIntegrallyClosed R] {u : R} (h : (l : R) ^ 3 ∣ u ^ l - 1) : ∃ t, u = 1 + (ζ - 1) * t ∧ ∀ w : Ideal R, w.IsPrime → (l : R) ∈ w → ∃ j < l, t - ∑ i ∈ range j, ζ ^ i ∈ w := by
  have p0 := sub_ne_zero.2 (z.ne_one hl.out.one_lt)
  obtain ⟨b, e, b', e'⟩ := exists_mul_sub_one_eq_sub_one_pow_mul z
  obtain ⟨c, h⟩ := h
  replace h : u ^ l - 1 = (ζ - 1) ^ l * (l * (b * b' * c)) := by rw [h]; linear_combination (l * b' * c) * e + (l ^ 2 * c) * e'
  let f := algebraMap R (FractionRing R)
  have fi := IsFractionRing.injective R (FractionRing R)
  have q0 : f ζ - 1 ≠ 0 := sub_ne_zero.2 ((z.map_of_injective fi).ne_one hl.out.one_lt)
  have mo := monic_prod_X_sub_C (fun j => ∑ i ∈ range j, ζ ^ i) (range l)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral R ((f u - 1) / (f ζ - 1)) from ⟨_ - C (l * (b * b' * c)), mo.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by
      rw [natDegree_finsetProd_X_sub_C_eq_card, card_range]; exact hl.out.pos))), mul_left_cancel₀ (pow_ne_zero l q0) (by
    have := congrArg f h
    simp only [eval₂_sub, eval₂_finsetProd, eval₂_X, eval₂_C]
    simp only [map_sum, map_pow, map_sub, map_mul f (_ ^ _), map_one] at this ⊢
    rw [mul_sub, sub_one_pow_mul_prod_geom_sum (z.map_of_injective fi), mul_div_cancel₀ _ q0, add_sub_cancel, this, sub_self, mul_zero])⟩)
  have e : u = 1 + (ζ - 1) * t := fi (by rw [map_add, map_mul, ht, map_sub, map_one, mul_div_cancel₀ _ q0, add_sub_cancel])
  refine ⟨t, e, fun w m o => ?_⟩
  rw [e, ← sub_one_pow_mul_prod_geom_sum z] at h
  exact (Ideal.IsPrime.prod_mem_iff.1 (mul_left_cancel₀ (pow_ne_zero l p0) h ▸ w.mul_mem_right _ o)).imp fun _ a => ⟨mem_range.1 a.1, a.2⟩
theorem pow_dvd_sub_one_mul_of_pow_succ_dvd {t : R} {M : ℕ} (h : (l : R) ^ (M + 1) ∣ (1 + (ζ - 1) * t) ^ l - 1) (o : ∀ w : Ideal R, w.IsMaximal → (l : R) ∈ w → t ∈ w) : (l : R) ^ M ∣ (ζ - 1) * t := by
  have p0 := sub_ne_zero.2 (z.ne_one hl.out.one_lt)
  obtain ⟨b, e, -⟩ := exists_mul_sub_one_eq_sub_one_pow_mul z
  obtain ⟨c, h⟩ := h
  rw [← sub_one_pow_mul_prod_geom_sum z, ← mul_prod_erase _ _ (mem_range.2 hl.out.pos), sum_range_zero, sub_zero] at h
  refine IsCoprime.dvd_of_dvd_mul_right (IsCoprime.pow_left (IsCoprime.prod_right fun j a => by_contra fun n => ?_)) ⟨b * c, mul_left_cancel₀ (pow_ne_zero l p0) (by linear_combination (ζ - 1) * h + (l ^ M * c) * e)⟩
  obtain ⟨w, m, s⟩ := Ideal.exists_le_maximal _ (mt (Ideal.sup_eq_top_iff_isCoprime _ _).1 n)
  have a1 := s (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have := dvd_of_geom_sum_mem_prime z m.isPrime a1 (by simpa using w.sub_mem (o w m a1) (s (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
  exact (mem_erase.1 a).1 (Nat.eq_zero_of_dvd_of_lt this (mem_range.1 (mem_erase.1 a).2))
end
theorem finite_maximal_ideals_containing_prime (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [NumberField K] : {v : Ideal (𝓞 K) | v.IsMaximal ∧ (l : 𝓞 K) ∈ v}.Finite :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(l : 𝓞 K)})).finite_toSet.subset fun v o => (mem_normalizedFactors_iff_isMaximal_and_le (by simpa using (Fact.out : l.Prime).ne_zero)).2 ⟨o.1, (Ideal.span_singleton_le_iff_mem _).2 o.2⟩
theorem rootsOfUnityInQuotientBound_holds : RootsOfUnityInQuotientBound := by
  intro l hl K _ _ _ ⟨ζ, z⟩ M hM
  obtain ⟨M, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by have := hl.out.pos; omega⟩
  have z' := z.toInteger_isPrimitiveRoot
  generalize z.toInteger = ξ at z'
  obtain ⟨-, -, b, e⟩ := exists_mul_sub_one_eq_sub_one_pow_mul z'
  have := (finite_maximal_ideals_containing_prime l K).to_subtype
  have l0 : Ideal.span {(l : 𝓞 K)} ≠ ⊥ := by simpa using hl.out.ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot _ l0
  have d : ∀ x : {x : 𝓞 K ⧸ Ideal.span {(l : 𝓞 K) ^ (M + 3)} | x ^ l = 1}, (l : 𝓞 K) ^ (M + 3) ∣ x.1.out ^ l - 1 := fun x =>
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by rw [map_pow, Ideal.Quotient.mk_out, map_one]; exact x.2))
  choose t t1 j j1 j2 using fun x => exists_eq_one_add_mul_of_cube_dvd_pow_sub_one z' ((pow_dvd_pow _ le_add_self).trans (d x))
  let J := fun x (v : {v : Ideal (𝓞 K) | v.IsMaximal ∧ (l : 𝓞 K) ∈ v}) => (⟨_, j1 x v v.2.1.isPrime v.2.2⟩ : Fin l)
  have k : ∀ x y, J x = J y → (l : 𝓞 K) ^ (M + 2) ∣ x.1.out - y.1.out := fun x y h => by
    obtain ⟨c, hc⟩ := d y
    have y1 : y.1.out ^ (l - 1) * y.1.out = y.1.out ^ l := pow_sub_one_mul hl.out.ne_zero _
    have q : 1 + (ξ - 1) * ((t x - t y) * y.1.out ^ (l - 1) + l * (b * l ^ (M + 1) * c)) = x.1.out * y.1.out ^ (l - 1) := by
      linear_combination -(y.1.out ^ (l - 1)) * t1 x + y.1.out ^ (l - 1) * t1 y - y1 - hc - (l ^ (M + 2) * c) * e
    have := pow_dvd_sub_one_mul_of_pow_succ_dvd z' (M := M + 2) (by
      rw [q, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, map_mul, map_pow, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, mul_pow, ← pow_mul, mul_comm (l - 1), pow_mul, x.2, y.2]; simp) fun w m o =>
      w.add_mem (w.mul_mem_right _ (by
        have := w.sub_mem (j2 x w m.isPrime o) (j2 y w m.isPrime o)
        rwa [show j x w _ o = j y w _ o from congrArg Fin.val (congrFun h ⟨w, m, o⟩), sub_sub_sub_cancel_right] at this)) (w.mul_mem_right _ o)
    rw [← add_sub_cancel_left 1 (_ * _), q] at this
    obtain ⟨c', h'⟩ := this
    exact ⟨c' * y.1.out - x.1.out * l * c, by linear_combination y.1.out * h' - x.1.out * y1 - x.1.out * hc⟩
  have : Nonempty {x : 𝓞 K ⧸ Ideal.span {(l : 𝓞 K) ^ (M + 3)} | x ^ l = 1} := ⟨⟨1, one_pow l⟩⟩
  choose c hc using fun x => k x _ (Function.invFun_eq ⟨x, rfl⟩).symm
  refine (Nat.card_le_card_of_injective (fun x => (J x, Ideal.Quotient.mk (Ideal.span {(l : 𝓞 K)}) (c x))) fun x y h => Subtype.ext ?_).trans_eq ?_
  · obtain ⟨a, h2⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Prod.snd h))
    have h1 := hc x
    rw [show J x = J y from congrArg Prod.fst h] at h1
    rw [← Ideal.Quotient.mk_out x.1, ← Ideal.Quotient.mk_out y.1, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨a, by linear_combination h1 - hc y + l ^ (M + 2) * h2⟩
  · rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast, RingOfIntegers.rank, IsTotallyComplex.finrank, ← pow_add, sz, Nat.card_coe_set_eq, two_mul, add_assoc]
end ProPGrothendieck.NumberFieldCase₂.H
