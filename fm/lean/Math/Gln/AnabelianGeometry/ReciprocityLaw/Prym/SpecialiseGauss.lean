import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
open MvPolynomial

variable {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring k} {t : I → Ω}
  {R : ValuationSubring Ω}

theorem exists_valuationSubring_centre {A : Type} [CommRing A] (f : A →+* Ω)
    (hf : Function.Injective f) (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ R : ValuationSubring Ω, ∀ a, f a ∈ R ∧ (R.valuation (f a) = 1 ↔ a ∉ 𝔭) := by
  have hu (s : 𝔭.primeCompl) : IsUnit (f s) :=
    ((map_ne_zero_iff f hf).2 fun h : s.1 = 0 => s.2 (h.symm ▸ 𝔭.zero_mem)).isUnit
  obtain ⟨R, hR, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing (IsLocalization.lift hu : Localization.AtPrime 𝔭 →+* Ω)
  refine ⟨R, fun a => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime 𝔭) hu a]
  exact ⟨hR _, (R.valuation_eq_one_iff ⟨_, hR _⟩).symm.trans <|
    (isUnit_map_iff ((IsLocalization.lift hu).codRestrict R.toSubring hR) _).trans
      (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 a)⟩

structure IsGauss (O : ValuationSubring k) (t : I → Ω) (R : ValuationSubring Ω) : Prop where
  const_mem : ∀ c, algebraMap k Ω c ∈ R ↔ c ∈ O
  var_mem : ∀ i, t i ∈ R
  coeff_le : ∀ (P : MvPolynomial I k) m,
    R.valuation (algebraMap k Ω (P.coeff m)) ≤ R.valuation (aeval t P)

theorem exists_isGauss (ht : AlgebraicIndependent k t) (O : ValuationSubring k) :
    ∃ R, IsGauss O t R := by
  classical
  have := RingHom.ker_isPrime (map (σ := I) (IsLocalRing.residue O))
  obtain ⟨R, hR⟩ := exists_valuationSubring_centre ((aeval t).toRingHom.comp (map O.subtype))
    (fun _ _ h => map_injective _ O.subtype_injective (ht h))
    (RingHom.ker (map (σ := I) (IsLocalRing.residue O)))
  have hC (c : O) : algebraMap k Ω c ∈ R ∧ (R.valuation (algebraMap k Ω c) = 1 ↔ IsUnit c) := by
    simpa using hR (C c)
  have hconst (c : k) : algebraMap k Ω c ∈ R ↔ c ∈ O := by
    refine ⟨fun h => by_contra fun hc => ?_, fun h => (hC ⟨c, h⟩).1⟩
    have h₀ : c ≠ 0 := fun h => hc (h ▸ zero_mem O)
    obtain ⟨h₁, h₂⟩ := hC ⟨c⁻¹, (O.mem_or_inv_mem c).resolve_left hc⟩
    simp only [O.valuation_eq_one_iff, ← R.valuation_le_one_iff, map_inv₀, inv_eq_one] at h h₁ h₂
    rw [inv_le_one₀ (by simpa [pos_iff_ne_zero] using h₀)] at h₁
    exact hc ((O.valuation_le_one_iff c).1 (h₂.1 (h.antisymm h₁)).le)
  refine ⟨R, hconst, fun i => by simpa using (hR (X i)).1, fun P m => ?_⟩
  by_cases hm : P.coeff m = 0
  · simp [hm]
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image
    (fun m => R.valuation (algebraMap k Ω (P.coeff m))) ⟨m, mem_support_iff.2 hm⟩
  simp only [mem_support_iff] at hj hmax
  obtain ⟨Q, hQ⟩ : C (P.coeff j)⁻¹ * P ∈ Set.range (map O.subtype) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, ?_⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.1 hc
    rw [mem_support_iff, coeff_C_mul] at hi
    rw [← hconst, ← R.valuation_le_one_iff, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i (right_ne_zero_of_mul hi)) zero_le
  have h₁ : Q.coeff j = 1 := by simpa [coeff_map, hj] using congrArg (·.coeff j) hQ
  have h₂ : R.valuation (aeval t (map O.subtype Q)) = 1 := (hR Q).2.2 fun h => by
    simpa [coeff_map, h₁] using congrArg (·.coeff j) (RingHom.mem_ker.1 h)
  rw [hQ, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ (by simpa using hj)] at h₂
  exact h₂ ▸ hmax m hm

theorem exists_extension [IsAlgClosed Ω] (ht : IsTranscendenceBasis k t) (σ : k ≃+* k) :
    ∃ τ : Ω ≃+* Ω, (∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (σ c)) ∧ ∀ i, τ (t i) = t i := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis t ht
  let e := ht.1.aevalEquiv.toRingEquiv
  obtain ⟨τ, hτ⟩ : ∃ τ : Ω ≃+* Ω, ∀ P, τ (aeval t P) = aeval t (mapEquiv I σ P) :=
    ⟨_, fun P => (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω
      (e.symm.trans ((mapEquiv I σ).trans e)) (e P)).trans
        (congrArg (fun Q => aeval t (mapEquiv I σ Q)) (e.symm_apply_apply P))⟩
  exact ⟨τ, fun c => by simpa using hτ (C c), fun i => by simpa using hτ (X i)⟩

namespace IsGauss
variable (h : IsGauss O t R)
include h

theorem exists_coeff {P : MvPolynomial I k} (hP : P ≠ 0) :
    ∃ c ∈ P.coeffs, c ≠ 0 ∧ R.valuation (aeval t P) = R.valuation (algebraMap k Ω c) := by
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image
    (fun m => R.valuation (algebraMap k Ω (P.coeff m))) (support_nonempty.2 hP)
  refine ⟨_, mem_coeffs_iff.2 ⟨j, hj, rfl⟩, mem_support_iff.1 hj, le_antisymm ?_ (h.coeff_le P j)⟩
  rw [aeval_def, eval₂_eq]
  refine R.valuation.map_sum_le fun m hm => ?_
  rw [map_mul]
  exact mul_le_of_le_of_le_one (hmax m hm)
    ((R.valuation_le_one_iff _).2 (prod_mem fun i _ => pow_mem (h.var_mem i) _))

theorem exists_unit_multiple {P : MvPolynomial I k} (hP : P ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ R.valuation (aeval t (C c * P)) = 1 := by
  obtain ⟨c, -, h₀, hc⟩ := h.exists_coeff hP
  exact ⟨c⁻¹, inv_ne_zero h₀, by simp [hc, h₀]⟩

theorem valuation_sub_lt (ψ : MvPolynomial I k →+* Ω)
    (hC : ∀ c ∈ O, R.valuation (ψ (C c) - algebraMap k Ω c) < 1)
    (hX : ∀ i, R.valuation (ψ (X i) - t i) < 1) {P : MvPolynomial I k}
    (hP : R.valuation (aeval t P) ≤ 1) : R.valuation (ψ P - aeval t P) < 1 := by
  let S : Subsemiring (MvPolynomial I k) :=
    { carrier := {P | aeval t P ∈ R ∧ R.valuation (ψ P - aeval t P) < 1}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => ⟨by simpa using add_mem ha.1 hb.1, by
        simpa [add_sub_add_comm] using R.valuation.map_add_lt ha.2 hb.2⟩
      mul_mem' := fun {a b} ha hb => ⟨by simpa using mul_mem ha.1 hb.1, by
        rw [show ψ (a * b) - aeval t (a * b) = (ψ a - aeval t a) * (ψ b - aeval t b + aeval t b) +
          (ψ b - aeval t b) * aeval t a by simp only [map_mul]; ring]
        refine R.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
        · exact mul_lt_one_of_lt_of_le ha.2
            (R.valuation.map_add_le hb.2.le ((R.valuation_le_one_iff _).2 hb.1))
        · exact mul_lt_one_of_lt_of_le hb.2 ((R.valuation_le_one_iff _).2 ha.1)⟩ }
  have hm (m) := (R.valuation_le_one_iff _).1 ((h.coeff_le P m).trans hP)
  have hCS (m) : C (P.coeff m) ∈ S :=
    ⟨by simpa using hm m, by simpa using hC _ ((h.const_mem _).1 (hm m))⟩
  have hXS (i) : X i ∈ S := ⟨by simpa using h.var_mem i, by simpa using hX i⟩
  have : eval₂ C X P ∈ S := eval₂_mem (fun m _ => hCS m) hXS
  exact (eval₂_eta P ▸ this).2

theorem algebraicIndependent {t' : I → Ω} (ht' : ∀ i, R.valuation (t' i - t i) < 1) :
    AlgebraicIndependent k t' := by
  refine algebraicIndependent_iff.2 fun P hP => by_contra fun h₀ => ?_
  obtain ⟨c, -, hc⟩ := h.exists_unit_multiple h₀
  have := h.valuation_sub_lt (aeval t').toRingHom (by simp) (by simpa using ht') hc.le
  rw [show (aeval t').toRingHom (C c * P) = 0 by simp [hP], zero_sub, Valuation.map_neg] at this
  exact this.ne hc

theorem inertia (τ : Ω →+* Ω)
    (hC : ∀ c ∈ O, R.valuation (τ (algebraMap k Ω c) - algebraMap k Ω c) < 1)
    (hX : ∀ i, τ (t i) = t i) {z : Ω} (hz : z ∈ IntermediateField.adjoin k (Set.range t))
    (hR : z ∈ R) : R.valuation (τ z - z) < 1 := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k t z).1 hz
  obtain rfl | hQ := eq_or_ne Q 0
  · simp
  obtain ⟨c, h₀, hc⟩ := h.exists_unit_multiple hQ
  have key (P : MvPolynomial I k) :
      R.valuation (aeval t P) ≤ 1 → R.valuation (τ (aeval t P) - aeval t P) < 1 :=
    h.valuation_sub_lt (τ.comp (aeval t).toRingHom) (by simpa using hC) (by simp [hX])
  rw [show aeval t P / aeval t Q = aeval t (C c * P) / aeval t (C c * Q) by
    simp [mul_div_mul_left, h₀]] at hR ⊢
  rw [← R.valuation_le_one_iff, map_div₀, hc, div_one] at hR
  have ha := key _ hR
  have hb := key _ hc.le
  generalize aeval t (C c * P) = a, aeval t (C c * Q) = b at ha hb hR hc
  have hb₀ : b ≠ 0 := by rintro rfl; simp at hc
  have hτb := (map_ne_zero τ).2 hb₀
  rw [show τ (a / b) - a / b = (τ a - a - (τ b - b) * (a / b)) / τ b by
    rw [map_div₀]; field_simp; ring, map_div₀, R.valuation.map_eq_of_sub_lt (hb.trans_eq hc.symm),
    hc, div_one]
  exact R.valuation.map_sub_lt ha (by simpa [hc] using mul_lt_one_of_lt_of_le hb hR)

end IsGauss

theorem exists_finset_values [IsAlgClosed k] (ht : IsTranscendenceBasis k t) (z : Ω) :
    ∃ S : Finset k, ∀ (O : ValuationSubring k) R, IsGauss O t R →
      ∃ c ∈ S, R.valuation z = R.valuation (algebraMap k Ω c) := by
  classical
  obtain rfl | hz := eq_or_ne z 0
  · exact ⟨{0}, by simp⟩
  obtain ⟨F, hF, hFz⟩ := ht.isAlgebraic.isAlgebraic z
  choose P hP using fun i => ht.1.aevalEquiv.surjective (F.coeff i)
  choose! root hroot using fun (c : k) (n : ℕ) (hn : 0 < n) => IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨F.support.biUnion fun i => F.support.biUnion fun j =>
    (P i).coeffs.biUnion fun a => (P j).coeffs.image fun b => root (a / b) (j - i), fun O R h => ?_⟩
  choose! c hmem h₀ hc using fun i (hi : i ∈ F.support) => h.exists_coeff (P := P i) fun h =>
    Polynomial.mem_support_iff.1 hi (by rw [← hP, h, map_zero])
  let term (i : ℕ) := aeval t (P i) * z ^ i
  have hsum : ∑ i ∈ F.support, term i = 0 := by
    rw [← hFz, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP]; rfl
  obtain ⟨i, hi, j, hj, hij, he⟩ : ∃ i ∈ F.support, ∃ j ∈ F.support, i < j ∧
      R.valuation (term i) = R.valuation (term j) := by
    obtain ⟨j, hj, hmax⟩ := F.support.exists_max_image (R.valuation ∘ term)
      (Polynomial.support_nonempty.2 hF)
    by_contra! hne
    have := R.valuation.map_sum_eq_of_lt (f := term) hj fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact (hmax i hi.1).lt_of_ne
        ((lt_or_gt_of_ne hi.2).elim (hne i hi.1 j hj) fun h => (hne j hj i hi.1 h).symm)
    rw [hsum, map_zero, map_mul, hc j hj] at this
    simp [h₀ j hj, hz] at this
  refine ⟨root (c i / c j) (j - i), ?_, (pow_left_inj₀ zero_le zero_le (Nat.sub_pos_of_lt hij).ne').1 ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨i, hi, j, hj, _, hmem i hi, _, hmem j hj, rfl⟩
  simp only [term, map_mul, map_pow, hc i hi, hc j hj] at he
  rw [← map_pow _ (algebraMap k Ω _), ← map_pow _ (root _ _), hroot _ _ (Nat.sub_pos_of_lt hij),
    map_div₀, map_div₀, pow_sub₀ _ (by simpa using hz) hij.le, ← div_eq_mul_inv,
    div_eq_div_iff (by simp [hz]) (by simpa using h₀ j hj), he, mul_comm]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
