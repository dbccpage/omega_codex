import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial

def unitsCountableModConstants (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ (M : Type) (_ : Countable M) (μ : A → M), ∀ u v, IsUnit u → IsUnit v → μ u = μ v → ∃ c : K, v = algebraMap K A c * u

section
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem mem_range_algebraMap_of_mul_eq {T : A} {a b : K} (ha : a ≠ 0) (h : algebraMap K A a * T = algebraMap K A b) :
    T ∈ Set.range (algebraMap K A) := by
  refine ⟨a⁻¹ * b, ?_⟩
  rw [map_mul, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

theorem countable_nonconstant_isUnit_and_sub_one (h : unitsCountableModConstants K A) :
    {T : A | IsUnit T ∧ IsUnit (T - 1) ∧ T ∉ Set.range (algebraMap K A)}.Countable := by
  obtain ⟨M, _, μ, hμ⟩ := h
  refine Set.MapsTo.countable_of_injOn (f := fun T => (μ T, μ (T - 1))) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  rintro T ⟨h1, h2, h3⟩ U ⟨k1, k2, -⟩ e
  obtain ⟨r, hr⟩ := hμ T U h1 k1 (congrArg Prod.fst e)
  obtain ⟨s, hs⟩ := hμ _ _ h2 k2 (congrArg Prod.snd e)
  have e1 : algebraMap K A (r - s) * T = algebraMap K A (1 - s) := by
    rw [map_sub, map_sub, map_one]; linear_combination hs - hr
  by_cases hrs : r - s = 0
  · rw [hrs, map_zero, zero_mul, map_sub, map_one] at e1
    linear_combination (-1 : A) * hs - (T - 1) * e1
  · exact absurd (mem_range_algebraMap_of_mul_eq hrs e1) h3

theorem countable_setOf_isUnit_sub_algebraMap [Nontrivial A] (h : unitsCountableModConstants K A) {T : A} (hT : T ∉ Set.range (algebraMap K A)) :
    {y : K | IsUnit (T - algebraMap K A y)}.Countable := by
  obtain ⟨M, _, μ, hμ⟩ := h
  refine Set.MapsTo.countable_of_injOn (f := fun y => μ (T - algebraMap K A y)) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro y hy z hz e
  obtain ⟨r, hr⟩ := hμ _ _ hy hz e
  have e1 : algebraMap K A (1 - r) * T = algebraMap K A (z - r * y) := by
    rw [map_sub, map_sub, map_one, map_mul]; linear_combination hr
  by_cases h1 : 1 - r = 0
  · rw [h1, map_zero, zero_mul, eq_comm, map_eq_zero] at e1
    linear_combination (-1 : K) * e1 + y * h1
  · exact absurd (mem_range_algebraMap_of_mul_eq h1 e1) hT

theorem ringHom_apply_mem_range_algebraMap [Nontrivial A] [Uncountable K] (h : unitsCountableModConstants K A) (φ : K →+* A) (c : K) :
    φ c ∈ Set.range (algebraMap K A) := by
  by_contra hc
  have h1 : {d : K | φ d ∉ Set.range (algebraMap K A)}.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := φ) ?_ φ.injective.injOn (countable_nonconstant_isUnit_and_sub_one h)
    intro d hd
    refine ⟨?_, ?_, hd⟩
    · refine (IsUnit.mk0 d ?_).map φ
      rintro rfl; exact hd ⟨0, by simp⟩
    · have : d - 1 ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl; exact hd ⟨1, by simp⟩
      simpa using (IsUnit.mk0 _ this).map φ
  have h2 : {d : K | φ d ∈ Set.range (algebraMap K A)}.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun d => c + d) ?_ (add_right_injective c).injOn h1
    rintro d ⟨a, ha⟩ ⟨b, hb⟩
    exact hc ⟨b - a, by rw [map_sub, ha, hb, map_add]; ring⟩
  have h3 := h2.union h1
  apply Set.not_countable_univ (α := K)
  exact h3.mono fun d _ => em _
end

theorem unitsCountableModConstants_away {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) : unitsCountableModConstants K (Localization.Away f) := by
  classical
  have hc : {g : K[X] | g.Monic ∧ ∃ m, g ∣ f ^ m}.Countable := by
    have : ∀ m : ℕ, {g : K[X] | g.Monic ∧ g ∣ f ^ m}.Countable := fun m =>
      (Set.finite_coe_iff.mp (@Finite.of_fintype _ (fintypeSubtypeMonicDvd _ (pow_ne_zero m hf)))).countable
    refine (Set.countable_iUnion this).mono ?_
    rintro g ⟨h1, m, h2⟩
    exact Set.mem_iUnion.2 ⟨m, h1, h2⟩
  have key : ∀ u : Localization.Away f, ∃ z : {g : K[X] | g.Monic ∧ ∃ m, g ∣ f ^ m} × ℕ, IsUnit u →
      ∃ c : K, c ≠ 0 ∧ u * algebraMap K[X] _ f ^ z.2 = algebraMap K _ c * algebraMap K[X] _ z.1.1 := by
    intro u
    by_cases hu : IsUnit u
    swap
    · exact ⟨(⟨1, monic_one, 0, one_dvd _⟩, 0), fun h => absurd h hu⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f u
    have h1 : IsUnit (algebraMap K[X] (Localization.Away f) a) :=
      ha ▸ hu.mul ((IsLocalization.Away.algebraMap_isUnit f).pow n)
    obtain ⟨m, hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff f).1 h1
    have a0 : a ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero m hf) hm
    have l0 : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 a0
    have e : C a.leadingCoeff * (a * C a.leadingCoeff⁻¹) = a := by
      rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ l0, C_1, mul_one]
    refine ⟨(⟨a * C a.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv a0, m, (Dvd.intro_left _ e).trans hm⟩, n), fun _ => ⟨_, l0, ?_⟩⟩
    rw [ha, IsScalarTower.algebraMap_apply K K[X], ← map_mul, algebraMap_eq, e]
  choose μ hμ using key
  have := hc.to_subtype
  refine ⟨_, inferInstance, μ, fun u v hu hv e => ?_⟩
  obtain ⟨c, c0, hc⟩ := hμ u hu
  obtain ⟨d, -, hd⟩ := hμ v hv
  rw [← e] at hd
  refine ⟨d * c⁻¹, ((IsLocalization.Away.algebraMap_isUnit f).pow (μ u).2).mul_right_cancel ?_⟩
  rw [hd, mul_assoc, hc, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ c0]

theorem X_mul_X_sub_one_mul_X_sub_C_ne_zero {K : Type} [Field K] (x : K) : (X * (X - 1) * (X - C x) : K[X]) ≠ 0 :=
  mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero x)

theorem injective_algebraMap_polynomial_away {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) : Function.Injective (algebraMap K[X] (Localization.Away f)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

theorem isomorphicPuncturedLines_of (hRK : RingHomPreservesConstants) : IsomorphicPuncturedLines := by
  intro p _ K _ _ _ _ x
  by_cases hK : Countable K
  · exact Set.to_countable _
  have : Uncountable K := ⟨hK⟩
  have hx := unitsCountableModConstants_away (X_mul_X_sub_one_mul_X_sub_C_ne_zero x)
  have := (injective_algebraMap_polynomial_away (X_mul_X_sub_one_mul_X_sub_C_ne_zero x)).nontrivial
  refine (Set.countable_iUnion fun θ : K →ₐ[ℚ_[p]] K => (countable_nonconstant_isUnit_and_sub_one hx).biUnion fun T hT =>
    (countable_setOf_isUnit_sub_algebraMap hx hT.2.2).preimage_of_injOn (f := θ) θ.injective.injOn).mono ?_
  rintro y ⟨ψ⟩
  set g : K[X] := X * (X - 1) * (X - C y) with hg
  let φ := ψ.symm.toRingHom.comp (algebraMap K[X] (Localization.Away g))
  have φi : Function.Injective φ := ψ.symm.injective.comp (injective_algebraMap_polynomial_away (X_mul_X_sub_one_mul_X_sub_C_ne_zero y))
  have hu : IsUnit (φ g) := (IsLocalization.Away.algebraMap_isUnit g).map ψ.symm.toRingHom
  rw [hg, map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, map_sub, map_sub, map_one] at hu
  choose θ hθ using ringHom_apply_mem_range_algebraMap hx (φ.comp C)
  have ai := (algebraMap K (Localization.Away (X * (X - 1) * (X - C x) : K[X]))).injective
  let θ' : K →+* K :=
    { toFun := θ
      map_one' := ai (by rw [hθ, map_one, map_one])
      map_zero' := ai (by rw [hθ, map_zero, map_zero])
      map_mul' := fun a b => ai (by rw [hθ, map_mul, map_mul, hθ, hθ])
      map_add' := fun a b => ai (by rw [hθ, map_add, map_add, hθ, hθ]) }
  let η : K →ₐ[ℚ_[p]] K := { θ' with commutes' := (hRK p K).2 K θ' }
  have hη : ∀ c, algebraMap K _ (η c) = φ (C c) := hθ
  simp only [Set.mem_iUnion]
  refine ⟨η, φ X, ⟨hu.1.1, hu.1.2, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := (Algebra.IsAlgebraic.algHom_bijective η).2 c
    exact X_ne_C d (φi (hc.symm.trans (hη d)))
  · show IsUnit (φ X - algebraMap K _ (η y))
    rw [hη]; exact hu.2
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
