import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
open IsLocalRing PowerSeries
namespace ArtinSoluble.L
namespace Bdry
variable {S R Γ : Type} [CommRing S] [IsNoetherianRing S] [CommRing R] [LinearOrderedCommGroupWithZero Γ]

theorem exists_first_max (v : Valuation S Γ) (hv : ∀ s, v s ≤ 1) (f : ℕ → S) :
    ∃ n, (∀ i, v (f i) ≤ v (f n)) ∧ ∀ i < n, v (f i) < v (f n) := by
  classical
  let J n : Ideal S := ⟨⟨⟨{s | v s ≤ v (f n)}, v.map_add_le⟩, by simp⟩,
    fun c s h => (v.map_mul c s).trans_le (mul_le_of_le_one_of_le (hv c) h)⟩
  obtain ⟨n, -, hn⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True) J ⟨0, trivial⟩
  have h : ∃ n, ∀ i, v (f i) ≤ v (f n) := ⟨n, fun i => (le_total _ _).elim id fun k =>
    hn (j := i) trivial (fun s hs => le_trans hs k) (le_refl (v (f i)))⟩
  exact ⟨_, Nat.find_spec h, fun i hi => not_le.1 fun k => Nat.find_min h hi fun j => (Nat.find_spec h j).trans k⟩

theorem gauss_lemma (v : Valuation S Γ) (hv : ∀ s, v s ≤ 1) (f g : S⟦X⟧) :
    ∃ n, ∀ i j, v (coeff i f) * v (coeff j g) ≤ v (coeff n (f * g)) := by
  obtain ⟨m, a, a'⟩ := exists_first_max v hv (coeff · f)
  obtain ⟨n, b, b'⟩ := exists_first_max v hv (coeff · g)
  refine ⟨m + n, fun i j => (mul_le_mul' (a i) (b j)).trans ?_⟩
  by_cases h : v (coeff m f) * v (coeff n g) = 0
  · simp [h]
  rw [coeff_mul, v.map_sum_eq_of_lt (j := (m, n)) (by simp), map_mul]
  rintro ⟨i, j⟩ k
  simp only [map_mul]
  obtain e | e : i < m ∨ j < n := by simp at k; omega
  · exact (mul_le_mul' le_rfl (b j)).trans_lt (mul_lt_mul_of_pos_right (a' i e) (zero_lt_iff.2 (right_ne_zero_of_mul h)))
  · exact (mul_le_mul' (a i) le_rfl).trans_lt (mul_lt_mul_of_pos_left (b' j e) (zero_lt_iff.2 (left_ne_zero_of_mul h)))

variable [IsLocalRing S] [IsDomain S]

theorem le_radical_of_forall_mem {c : S} (hc : c ≠ 0) (h : ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → c ∈ P) :
    maximalIdeal S ≤ (Ideal.span {c}).radical := by
  have key : (maximalIdeal S : Set S) ⊆ ⋃ P ∈ insert ⊥ (Ideal.span {c}).minimalPrimes, ((id P : Ideal S) : Set S) := fun s hs => by
    by_cases s0 : s = 0
    · exact Set.mem_biUnion (Set.mem_insert _ _) s0
    obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hs)
    have := hP.1.1
    have m := (Ideal.span_singleton_le_iff_mem _).1 hP.1.2
    refine Set.mem_biUnion (.inr (Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).2
      (h P this fun e => s0 (by simpa [e] using m))) ?_)) m
    exact (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP).trans
      (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc))
  obtain ⟨P, rfl | hP, k⟩ := (Ideal.subset_union_prime_finite ((Ideal.finite_minimalPrimes_of_isNoetherianRing S _).insert ⊥) ⊥ ⊥
    fun P h e _ => (h.resolve_left e).1.1).1 key
  · exact k.trans bot_le
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun Q hQ => k.trans (hP.2 hQ.symm ((le_maximalIdeal hQ.2.ne_top).trans k))

theorem exists_valuation {c : S} (hc : c ≠ 0) : ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation S Γ) (k : ℕ),
    (∀ s, v s ≤ 1) ∧ ∀ s ∈ maximalIdeal S ^ k, v s < v c := by
  obtain ⟨q, ⟨_, hq⟩, H⟩ := exists_maximal_of_wellFoundedGT (fun q : Ideal S => q.IsPrime ∧ c ∉ q) ⟨⊥, Ideal.isPrime_bot, hc⟩
  have hs := Ideal.Quotient.mk_surjective (I := q)
  have := IsLocalRing.of_surjective' _ hs
  have c0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hq
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_radical_of_forall_mem c0 fun P _ => not_imp_comm.1 fun e =>
    le_bot_iff.1 <| hs.forall.2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 <| H (y := P.comap (Ideal.Quotient.mk q))
      ⟨inferInstance, e⟩ (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) ha) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨A, hA, l⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap (S ⧸ q) (FractionRing (S ⧸ q)))
  let v := A.valuation.comap (algebraMap (S ⧸ q) _)
  have h1 s : v s ≤ 1 := A.valuation_le_one ⟨_, hA s⟩
  have h2 s (h : s ∈ maximalIdeal _) : v s < 1 := (A.valuation_lt_one_iff ⟨_, hA s⟩).1 fun e => h (l.1 s e)
  have h3 : 0 < v (Ideal.Quotient.mk q c) := A.valuation.pos_iff.2 (mt IsFractionRing.to_map_eq_zero_iff.1 c0)
  refine ⟨_, inferInstance, v.comap (Ideal.Quotient.mk q), k + 1, fun _ => h1 _, fun s h => ?_⟩
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk q) h
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ hs, pow_succ] at h
  obtain ⟨m, hm, e⟩ := Ideal.mem_span_singleton_mul.1 (Ideal.mul_mono_left hk h)
  rw [v.comap_apply, v.comap_apply, ← e, map_mul]
  exact mul_lt_of_lt_one_right h3 (h2 m hm)

theorem Coord.noZeroDivisors [IsNoetherianRing R] [IsAdicComplete (maximalIdeal S) S] {I : Ideal R} {T : R} {j : S →+* R}
    (K : Coord I T j) : NoZeroDivisors (Bdry I T) := by
  have := K.regular
  refine ⟨fun {x y} h => ?_⟩
  by_contra! H
  obtain ⟨m, hm⟩ := not_forall.1 (mt K.eq_zero H.1)
  obtain ⟨n, hn⟩ := not_forall.1 (mt K.eq_zero H.2)
  obtain ⟨Γ, _, v, k, hv, hk⟩ := exists_valuation (mul_ne_zero hm hn)
  rw [map_mul] at hk
  have key (x : Bdry I T) m (h : ∀ s ∈ maximalIdeal S ^ k, v s < v (K.coeff m x)) : ∃ (a : R) (i l : ℕ),
      x - algebraMap R _ a * inv I T ^ i ∈ ideal I T ^ k ∧ v (K.coeff m x) ≤ v (PowerSeries.coeff l (K.Φ a)) := by
    obtain ⟨a, i, ha⟩ := approx x k
    have := h _ (neg_mem (K.coeff_mem ha m))
    rw [map_sub, neg_sub, coeff_term] at this
    refine ⟨a, i, (m + i).toNat, ha, ?_⟩
    rw [← v.map_eq_of_sub_lt this]
    simp only [co, AddMonoidHom.mk'_apply]; split_ifs <;> simp
  obtain ⟨a, i, l, ha, va⟩ := key x m fun s h => (hk s h).trans_le (mul_le_of_le_one_right' (hv _))
  obtain ⟨b, i', l', hb, vb⟩ := key y n fun s h => (hk s h).trans_le (mul_le_of_le_one_left' (hv _))
  have e := Ideal.mul_sub_mul_mem _ ha hb
  rw [h, zero_sub, neg_mem_iff, mul_mul_mul_comm, ← map_mul, ← pow_add, term_mem_iff, K.mem_iff_nat, map_mul] at e
  obtain ⟨r, hr⟩ := gauss_lemma v hv (K.Φ a) (K.Φ b)
  exact (hk _ (e r)).not_ge ((mul_le_mul' va vb).trans (hr l l'))

end Bdry

instance Edge.isDomain {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (E : Edge p G) [IsAdicComplete (maximalIdeal Λ) Λ] [IsDomain Λ]
    [IsMulTorsionFree G] : IsDomain (E.𝔸 Λ) := by
  obtain ⟨E', hD, k⟩ := E.exists_top
  have := (E'.coord Λ hD).noZeroDivisors
  have := NoZeroDivisors.to_isDomain (E'.𝔸 Λ)
  exact (Edge.map_id_injective Λ k).isDomain

end ArtinSoluble.L
