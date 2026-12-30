import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PrimeOfEmbedding

open scoped NumberField

namespace MumfordTateTateForms

noncomputable section

section place

variable {q : ℕ} [Fact q.Prime] (ι : Qb →+* PadicAlgCl q)

theorem lmC5_norm_q : ‖(q : PadicAlgCl q)‖ < 1 := by
  have : (q : PadicAlgCl q) = ((q : ℚ_[q]) : PadicAlgCl q) := by simp [PadicAlgCl.coe_eq]
  rw [this, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)

theorem natCast_mem_placePrimeIdeal : (q : integralClosure ℤ Qb) ∈ placePrimeIdeal ι := by
  rw [mem_placePrimeIdeal_iff]
  have h : ((q : integralClosure ℤ Qb) : Qb) = (q : Qb) := map_natCast (integralClosure ℤ Qb).val q
  rw [h, map_natCast]
  exact lmC5_norm_q

theorem lmC5_loc (x : Qb) (hx : ‖ι x‖ ≤ 1) :
    ∃ a d : integralClosure ℤ Qb, d ∉ placePrimeIdeal ι ∧ x * d = a := by
  let K : IntermediateField ℚ Qb := IntermediateField.adjoin ℚ {x}
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  haveI : NumberField K := ⟨⟩
  let f : 𝓞 K →+* Qb := (K.val : K →+* Qb).comp (algebraMap (𝓞 K) K)
  have hf : ∀ y, f y ∈ integralClosure ℤ Qb := fun y =>
    (lmC5_int_iff _).2 ((NumberField.RingOfIntegers.isIntegral_coe y).map
      (K.val : K →+* Qb).toIntAlgHom)
  let j : 𝓞 K →+* integralClosure ℤ Qb := f.codRestrict (integralClosure ℤ Qb) hf
  have hj : ∀ y, ((j y : integralClosure ℤ Qb) : Qb) = ((y : K) : Qb) := fun y => rfl
  let P : Ideal (𝓞 K) := (placePrimeIdeal ι).comap j
  have hP : P ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 K) ∈ P := by
      show j q ∈ placePrimeIdeal ι
      rw [map_natCast]
      exact natCast_mem_placePrimeIdeal ι
    rw [h, Ideal.mem_bot] at hq
    exact (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero) hq
  haveI : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP _
  have hinj := IsLocalization.injective (M := P.primeCompl) (S := Localization.AtPrime P)
    P.primeCompl_le_nonZeroDivisors
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) xK
  have hb0 : (b : K) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hb (NumberField.RingOfIntegers.coe_eq_zero_iff.1 h0)
  have hxb : xK * (b : K) = (a : K) := by
    rw [← hab]; exact div_mul_cancel₀ _ hb0
  obtain ⟨c, hc⟩ := PreValuationRing.cond (algebraMap (𝓞 K) (Localization.AtPrime P) a)
    (algebraMap (𝓞 K) (Localization.AtPrime P) b)
  obtain ⟨⟨c₁, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
  have hs : j s ∉ placePrimeIdeal ι := by
    have := s.2
    rw [Ideal.mem_primeCompl_iff] at this
    exact this
  have hs1 : ‖ι ((j s : integralClosure ℤ Qb) : Qb)‖ = 1 := norm_eq_one_of_notMem_placePrimeIdeal ι hs
  rcases hc with hc | hc
  ·
    have e1 : a * c₁ = b * (s : 𝓞 K) := by
      apply hinj
      have := congrArg (· * algebraMap (𝓞 K) (Localization.AtPrime P) (s : 𝓞 K)) hc
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this
    have e2 : xK * (c₁ : K) = ((s : 𝓞 K) : K) := by
      have e1' : (a : K) * (c₁ : K) = (b : K) * ((s : 𝓞 K) : K) := by exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) e1
      apply mul_right_cancel₀ hb0
      rw [mul_right_comm, hxb, e1', mul_comm]
    have e3 : x * ((j c₁ : integralClosure ℤ Qb) : Qb) = ((j s : integralClosure ℤ Qb) : Qb) := by
      rw [hj, hj]
      have := congrArg (fun z : K => (z : Qb)) e2
      simpa using this
    by_cases hc1 : j c₁ ∈ placePrimeIdeal ι
    · exfalso
      rw [mem_placePrimeIdeal_iff] at hc1
      have : ‖ι x‖ * ‖ι ((j c₁ : integralClosure ℤ Qb) : Qb)‖ = 1 := by
        rw [← norm_mul, ← map_mul, e3, hs1]
      have h0 : 0 ≤ ‖ι ((j c₁ : integralClosure ℤ Qb) : Qb)‖ := norm_nonneg _
      nlinarith [mul_le_mul hx hc1.le h0 zero_le_one]
    · exact ⟨j s, j c₁, hc1, e3⟩
  ·
    have e1 : b * c₁ = a * (s : 𝓞 K) := by
      apply hinj
      have := congrArg (· * algebraMap (𝓞 K) (Localization.AtPrime P) (s : 𝓞 K)) hc
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this
    have e2 : xK * ((s : 𝓞 K) : K) = (c₁ : K) := by
      have e1' : (b : K) * (c₁ : K) = (a : K) * ((s : 𝓞 K) : K) := by exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) e1
      apply mul_right_cancel₀ hb0
      rw [mul_right_comm, hxb, mul_comm (c₁ : K), ← e1', mul_comm]
    have e3 : x * ((j s : integralClosure ℤ Qb) : Qb) = ((j c₁ : integralClosure ℤ Qb) : Qb) := by
      rw [hj, hj]
      have := congrArg (fun z : K => (z : Qb)) e2
      simpa using this
    exact ⟨j c₁, j s, hs, e3⟩

end place

end

end MumfordTateTateForms
