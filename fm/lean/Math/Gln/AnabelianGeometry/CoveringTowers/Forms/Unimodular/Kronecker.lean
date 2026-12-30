import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Polynomial NumberField

open Cardinal in
theorem nonempty_ringEquiv_complex (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have hp : Cardinal.mk ℚ_[p] ≤ 𝔠 :=
    mk_quotient_le.trans ((mk_subtype_le (α := ℕ → ℚ) _).trans (by simp))
  have h : Cardinal.mk (PadicAlgCl p) = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le hp aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (h ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (h.trans mk_complex.symm))

theorem dvd_map_of_primes {R : Type*} [CommRing R] [IsDedekindDomain R] (σ : R →+* R) {a : R}
    (h : ∀ P : Ideal R, P.IsPrime → a ∈ P → ∀ x ∈ P, σ x ∈ P) : a ∣ σ a := by
  suffices ∀ J : Ideal R, a ∈ J → J.map σ ≤ J from
    have ha := Ideal.mem_span_singleton_self a
    Ideal.mem_span_singleton.1 (this _ ha (Ideal.mem_map_of_mem σ ha))
  intro J
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ J hJ => simp [Ideal.isUnit_iff.1 hJ]
  | h₃ J P _ hP ih =>
    intro ha
    rw [Ideal.map_mul]
    exact Ideal.mul_mono (Ideal.map_le_iff_le_comap.2
      (h P (Ideal.isPrime_of_prime hP) (Ideal.mul_le_inf ha).1)) (ih (Ideal.mul_le_inf ha).2)

theorem map_aeval_rat {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] (φ : K →+* L)
    (x : K) (F : ℚ[X]) : φ (aeval x F) = aeval (φ x) F :=
  (aeval_algHom_apply φ.toRatAlgHom x F).symm

variable {m q w : ℕ} [NeZero m] {F : ℚ[X]}

variable (m q w F) in
def HasWeilValues : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ m → IsIntegral ℤ (aeval ζ F) ∧ ‖aeval ζ F‖ = q ^ w

theorem HasWeilValues.mul_conj (h : HasWeilValues m q w F) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    aeval ζ F * aeval ζ⁻¹ F = (q ^ w) ^ 2 := by
  rw [Complex.inv_eq_conj (hζ.norm'_eq_one (NeZero.ne m)), ← map_aeval_rat, Complex.mul_conj',
    (h ζ hζ).2]
  simp

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] {z : K}

theorem exists_ringHom_apply_eq {L : Type*} [Field L] [CharZero L] (hz : IsPrimitiveRoot z m) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) : ∃ φ : K →+* L, φ z = ζ := by
  obtain ⟨φ, hφ⟩ := (hz.embeddingsEquivPrimitiveRoots L (cyclotomic.irreducible_rat
    (NeZero.pos m))).surjective ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).2 hζ⟩
  exact ⟨φ, by simpa using congr(($hφ).1)⟩

theorem dvd_frobenius (hz : IsPrimitiveRoot z m) (hq : IsPrimePow q) {σ : K →+* K} (hσ : σ z = z ^ q)
    {a : 𝓞 K} {n : ℕ} (ha : a ∣ q ^ n) : a ∣ RingOfIntegers.mapRingHom σ a := by
  refine dvd_map_of_primes _ fun P hP haP x hx => ?_
  obtain ⟨l, k, hl, -, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have := Fact.mk hl
  have hlP : (l : 𝓞 K) ∈ P := hP.mem_of_pow_mem k (hP.mem_of_pow_mem n (by
    simpa using P.mem_of_dvd ha haP))
  have : CharP (𝓞 K ⧸ P) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hlP)
  have hz' : RingOfIntegers.mapRingHom σ hz.toInteger = hz.toInteger ^ l ^ k := RingOfIntegers.ext hσ
  have : ((Ideal.Quotient.mk P).comp (RingOfIntegers.mapRingHom σ)).toIntAlgHom =
      ((iterateFrobenius _ l k).comp (Ideal.Quotient.mk P)).toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz)
      (by simp [hz', iterateFrobenius_def])
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  simpa [hx] using congr($this x)

theorem HasWeilValues.exists_isOfFinOrder (h : HasWeilValues m q w F) (hz : IsPrimitiveRoot z m)
    (hq : IsPrimePow q) (hqm : q.Coprime m) :
    ∃ u : K, IsOfFinOrder u ∧ aeval (z ^ q) F = aeval z F * u := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hzq := hz.pow_of_coprime q hqm
  obtain ⟨σ, hσ⟩ := exists_ringHom_apply_eq hz hzq
  have hint {y : K} (hy : IsPrimitiveRoot y m) : IsIntegral ℤ (aeval y F) :=
    (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).1 <| by
      simpa [map_aeval_rat] using (h _ (hy.map_of_injective φ.injective)).1
  have hmul : (q : K) ^ (w * 2) = aeval z F * aeval z⁻¹ F := φ.injective <| by
    simp [map_aeval_rat, h.mul_conj (hz.map_of_injective φ.injective), pow_mul]
  obtain ⟨u, hu⟩ := dvd_frobenius hz hq hσ (a := ⟨_, hint hz⟩) (n := w * 2)
    ⟨⟨_, hint hz.inv⟩, RingOfIntegers.ext hmul⟩
  replace hu : σ (aeval z F) = aeval z F * u := congr((($hu : 𝓞 K) : K))
  rw [map_aeval_rat, hσ] at hu
  obtain ⟨n, hn, hun⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ (x := u) u.2 fun ψ => by
    have := congr(‖ψ $hu‖)
    rwa [map_mul, norm_mul, map_aeval_rat, map_aeval_rat, (h _ (hz.map_of_injective ψ.injective)).2,
      (h _ (hzq.map_of_injective ψ.injective)).2, left_eq_mul₀ (by simp [hq.ne_zero])] at this
  exact ⟨u, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hun⟩, hu⟩

end Cyclotomic

theorem HasWeilValues.cube (h : HasWeilValues m q w F) (hq : IsPrimePow q) (hqm : q.Coprime m)
    (h₂ : Odd m) (h₃ : Nat.Coprime 3 m) {L : Type*} [Field L] [CharZero L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) :
    aeval (ζ ^ (3 * q)) F * aeval ζ F ^ 3 = aeval (ζ ^ q) F ^ 3 * aeval (ζ ^ 3) F := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsCyclotomicExtension {m} ℚ K :=
    ⟨CyclotomicField m ℚ, inferInstance, inferInstance, CyclotomicField.isCyclotomicExtension m ℚ⟩
  have hz := IsCyclotomicExtension.zeta_spec m ℚ K
  obtain ⟨u, hu, e⟩ := h.exists_isOfFinOrder hz hq hqm
  obtain ⟨φ, hφ⟩ := exists_ringHom_apply_eq hz hζ
  obtain ⟨ψ, hψ⟩ := exists_ringHom_apply_eq hz (hζ.pow_of_coprime 3 h₃)
  have e₁ := congr(φ $e)
  have e₃ := congr(ψ $e)
  simp only [map_mul, map_aeval_rat, map_pow, hφ, hψ] at e₁ e₃
  rw [pow_mul, e₁, e₃]
  obtain ⟨r, -, rfl | rfl⟩ := hz.exists_pow_or_neg_mul_pow_of_isOfFinOrder h₂ hu <;>
    simp only [map_neg, map_pow, hφ, hψ] <;> ring

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
