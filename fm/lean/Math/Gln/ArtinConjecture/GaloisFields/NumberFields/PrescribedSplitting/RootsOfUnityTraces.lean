import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RealCyclotomicField
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Ideal Polynomial
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem two_roots {F : Type} [CommRing F] [IsDomain F] {x y : F} {n : ℕ} (hx : x ^ (n + 1) = 1) (hy : y ^ (n + 1) = 1)
    (h : y + y ^ n = x + x ^ n) : y = x ∨ y = x ^ n := by
  have : (y - x) * (y - x ^ n) = 0 := by linear_combination y * h - hy + hx
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

theorem card_le_of_pow {F : Type} [Field F] [Fintype F] {N : ℕ} (hN : 1 < N) (h : ∀ y : F, y ^ N = y) :
    Fintype.card F ≤ N := by
  classical
  have hne : (X ^ N - X : F[X]) ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hN]), natDegree_X_pow] at this
    simp at this; omega
  have hsub : (Finset.univ : Finset F).val ⊆ (X ^ N - X : F[X]).roots := by
    intro y _
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, h y, sub_self]
  have := card_le_degree_of_subset_roots hsub
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hN]), natDegree_X_pow] at this
  simpa using this

theorem prime_part {p f : ℕ} [hp : Fact p.Prime] (hf : 0 < f)
    (K C : Type) [Field K] [NumberField K] [Field C] [NumberField C] [Algebra C K]
    [IsCyclotomicExtension {p ^ f + 1} ℚ K]
    (τ : Gal(K/ℚ)) {θ : 𝓞 K} (hθ : IsPrimitiveRoot θ (p ^ f + 1)) (hgen : Algebra.adjoin ℤ {θ} = ⊤)
    (hτ : τ • θ = θ ^ (p ^ f))
    (hfix : ∀ c : 𝓞 C, τ • (algebraMap (𝓞 C) (𝓞 K) c) = algebraMap (𝓞 C) (𝓞 K) c)
    (wC : 𝓞 C) (hw : algebraMap (𝓞 C) (𝓞 K) wC = θ + θ ^ (p ^ f))
    (q : Ideal (𝓞 C)) [q.IsPrime] [q.LiesOver (span {(p : ℤ)})] :
    q.ramificationIdx ℤ = 1 ∧ q.inertiaDeg ℤ = f := by
  set m := p ^ f + 1 with hm
  have hpm : ¬ p ∣ m := by
    intro h
    have : p ∣ p ^ f := dvd_pow_self p hf.ne'
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right this).1 h))
  obtain ⟨⟨P, hP1, hP2⟩⟩ := q.nonempty_primesOver (S := 𝓞 K)
  have hP3 : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P q _
  have e1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hpm
  have e2 := Ideal.ramificationIdx_tower (R := ℤ) (q := q) (r := P)
  refine ⟨?_, ?_⟩
  · rw [e1] at e2; exact Nat.eq_one_of_mul_eq_one_right e2.symm
  have hpP : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    have : (p : ℤ) ∈ P.under ℤ := by rw [← hP3.over]; exact mem_span_singleton_self _
    simpa using this
  have hPt : P ≠ ⊤ := hP1.ne_top
  haveI : Nontrivial (𝓞 K ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hPt
  haveI : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpP
  haveI : IsDomain (𝓞 K ⧸ P) := Ideal.Quotient.isDomain P
  have FC : ∀ y : 𝓞 K, Ideal.Quotient.mk P y ^ (p ^ f) = Ideal.Quotient.mk P (τ • y) := by
    let φ₁ : 𝓞 K →+* 𝓞 K ⧸ P := (iterateFrobenius (𝓞 K ⧸ P) p f).comp (Ideal.Quotient.mk P)
    let φ₂ : 𝓞 K →+* 𝓞 K ⧸ P := (Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom _ _ τ)
    have : φ₁.toIntAlgHom = φ₂.toIntAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
      simp [φ₁, φ₂, iterateFrobenius_def, hτ]
    intro y
    have := congrArg (fun g => g y) this
    simpa [φ₁, φ₂, iterateFrobenius_def] using this
  have hq : q = P.under (𝓞 C) := hP2.over
  have key : ∀ (c : 𝓞 C) (N : ℕ), Ideal.Quotient.mk q (c ^ N) = Ideal.Quotient.mk q c ↔
      Ideal.Quotient.mk P (algebraMap (𝓞 C) (𝓞 K) c) ^ N = Ideal.Quotient.mk P (algebraMap _ _ c) := by
    intro c N
    rw [Ideal.Quotient.eq, ← map_pow (Ideal.Quotient.mk P), Ideal.Quotient.eq, hq, Ideal.under,
      Ideal.mem_comap, map_sub, map_pow]
  have hq0 : q ≠ ⊥ := by
    intro h0
    have : (p : ℤ) ∈ q.under ℤ := by rw [← (inferInstance : q.LiesOver (span {(p : ℤ)})).over]; exact mem_span_singleton_self _
    rw [h0] at this
    simp [hp.out.ne_zero] at this
  haveI : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hq0
  letI : Field (𝓞 C ⧸ q) := Ideal.Quotient.field q
  haveI : Finite (𝓞 C ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq0
  letI : Fintype (𝓞 C ⧸ q) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 C ⧸ q) = p ^ q.inertiaDeg ℤ := by
    rw [pow_inertiaDeg p q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have up : q.inertiaDeg ℤ ≤ f := by
    have : Fintype.card (𝓞 C ⧸ q) ≤ p ^ f := card_le_of_pow (Nat.one_lt_pow hf.ne' hp.out.one_lt) (fun y => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_pow, key, FC, hfix])
    rw [hcard] at this
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this
  have lo : f ≤ q.inertiaDeg ℤ := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    set k := q.inertiaDeg ℤ
    have hk : 0 < k := Ideal.inertiaDeg_pos q ℤ
    have h1 : Ideal.Quotient.mk q (wC ^ (p ^ k)) = Ideal.Quotient.mk q wC := by
      rw [map_pow, ← hcard, FiniteField.pow_card]
    rw [key, hw] at h1
    have hX : IsPrimitiveRoot (Ideal.Quotient.mk P θ) m := by
      refine hθ.idealQuotient_mk (by simpa using hPt) ?_
      rw [← pow_inertiaDeg p P]
      exact Nat.Coprime.pow_left _ (hp.out.coprime_iff_not_dvd.2 hpm)
    set X := Ideal.Quotient.mk P θ
    rw [map_add, map_pow, add_pow_char_pow, ← pow_mul, mul_comm, pow_mul] at h1
    have hX1 : X ^ (p ^ f + 1) = 1 := hX.pow_eq_one
    have hY1 : (X ^ (p ^ k)) ^ (p ^ f + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hX1, one_pow]
    have hlt2 : p ^ k < p ^ f := Nat.pow_lt_pow_right hp.out.one_lt hlt
    have hgt : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt
    rcases two_roots hX1 hY1 h1 with h2 | h2
    · have := hX.pow_inj (i := p ^ k) (j := 1) (by omega) (by omega) (by rw [h2, pow_one])
      omega
    · have := hX.pow_inj (i := p ^ k) (j := p ^ f) (by omega) (by omega) h2
      omega
  exact le_antisymm up lo

end ArtinGaloisProofs.SplitPrimesGaloisFields
