import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.PlaceOrbits
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.NormResidueSymbol
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly
open scoped NumberField

namespace ArtinGaloisProofs.RayClassCharacter
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain

variable {k : Fld} [NumberField k]

abbrev rayClassPrimeUnderPlace (k : Fld) [NumberField k] (v : QPlace) : HeightOneSpectrum (𝓞 k) := (ArtinSoluble.Brauer.Artin.pt k v).v

theorem mem_placeUnder_asIdeal_iff (v : QPlace) (d : 𝓞 k) : d ∈ (rayClassPrimeUnderPlace k v).asIdeal ↔ algebraMap (𝓞 k) AlgebraicIntegers₃ d ∈ v.ideal :=
  Iff.rfl

omit [NumberField k] in
theorem coe_alg (d : 𝓞 k) : ((algebraMap (𝓞 k) AlgebraicIntegers₃ d : AlgebraicIntegers₃) : Qb) = ((algebraMap (𝓞 k) k d : k) : Qb) := rfl

theorem intAt_of_le (v : QPlace) (y : k) (h : (rayClassPrimeUnderPlace k v).valuation k y ≤ 1) : IntAt v (y : Qb) := by
  obtain ⟨n, d, e⟩ := (rayClassPrimeUnderPlace k v).exists_primeCompl_mul_eq_of_integer y h
  refine ⟨algebraMap (𝓞 k) AlgebraicIntegers₃ n, algebraMap (𝓞 k) AlgebraicIntegers₃ d, d.2, ?_⟩
  rw [coe_alg, coe_alg, ← IntermediateField.coe_mul, e]

theorem le_of_intAt (v : QPlace) (y : k) (h : IntAt v (y : Qb)) : (rayClassPrimeUnderPlace k v).valuation k y ≤ 1 := by
  obtain ⟨a, b, hb, e⟩ := h
  by_contra hlt
  push Not at hlt
  obtain ⟨n, d, hnd | hnd⟩ := (rayClassPrimeUnderPlace k v).exists_primeCompl_mul_eq_or_mul_eq y
  · have h1 := congrArg ((rayClassPrimeUnderPlace k v).valuation k) hnd
    rw [map_mul, (rayClassPrimeUnderPlace k v).valuation_of_algebraMap, (rayClassPrimeUnderPlace k v).valuation_of_algebraMap,
      ((rayClassPrimeUnderPlace k v).intValuation_eq_one_iff_mem_primeCompl d).2 d.2, mul_one] at h1
    exact absurd (h1 ▸ (rayClassPrimeUnderPlace k v).intValuation_le_one n) (not_le.2 hlt)
  · have h1 := congrArg ((rayClassPrimeUnderPlace k v).valuation k) hnd
    rw [map_mul, (rayClassPrimeUnderPlace k v).valuation_of_algebraMap, (rayClassPrimeUnderPlace k v).valuation_of_algebraMap,
      ((rayClassPrimeUnderPlace k v).intValuation_eq_one_iff_mem_primeCompl d).2 d.2] at h1
    have hn : n ∈ (rayClassPrimeUnderPlace k v).asIdeal := by
      rw [← (rayClassPrimeUnderPlace k v).intValuation_lt_one_iff_mem]
      refine lt_of_le_of_ne ((rayClassPrimeUnderPlace k v).intValuation_le_one n) fun h2 => ?_
      rw [h2, mul_one] at h1
      exact absurd h1 (ne_of_gt hlt)
    have hP : algebraMap (𝓞 k) AlgebraicIntegers₃ d * b ∈ v.ideal := by
      have e2 : algebraMap (𝓞 k) AlgebraicIntegers₃ d * b = algebraMap (𝓞 k) AlgebraicIntegers₃ n * a := by
        apply NumberField.RingOfIntegers.ext
        have m1 : ((algebraMap (𝓞 k) AlgebraicIntegers₃ d * b : AlgebraicIntegers₃) : Qb) = ((algebraMap (𝓞 k) AlgebraicIntegers₃ d : AlgebraicIntegers₃) : Qb) * (b : Qb) := rfl
        have m2 : ((algebraMap (𝓞 k) AlgebraicIntegers₃ n * a : AlgebraicIntegers₃) : Qb) = ((algebraMap (𝓞 k) AlgebraicIntegers₃ n : AlgebraicIntegers₃) : Qb) * (a : Qb) := rfl
        rw [m1, m2, coe_alg, coe_alg, ← e, ← hnd, IntermediateField.coe_mul]
        ring
      rw [e2]
      exact v.ideal.mul_mem_right _ hn
    rcases v.isMaximal.isPrime.mem_or_mem hP with h3 | h3
    · exact d.2 h3
    · exact hb h3

theorem intAt_iff (v : QPlace) (y : k) : IntAt v (y : Qb) ↔ (rayClassPrimeUnderPlace k v).valuation k y ≤ 1 :=
  ⟨le_of_intAt v y, intAt_of_le v y⟩

omit [NumberField k] in
theorem coe_inv' (y : k) : ((y⁻¹ : k) : Qb) = (y : Qb)⁻¹ := by simp

theorem unitAt_iff (v : QPlace) (y : k) : UnitAt v (y : Qb) ↔ y ≠ 0 ∧ (rayClassPrimeUnderPlace k v).valuation k y = 1 := by
  unfold UnitAt
  rw [← coe_inv', intAt_iff, intAt_iff, map_inv₀]
  have e0 : (y : Qb) ≠ 0 ↔ y ≠ 0 := by simp
  rw [e0]
  constructor
  · rintro ⟨y0, h1, h2⟩
    exact ⟨y0, le_antisymm h1 ((inv_le_one₀ (((rayClassPrimeUnderPlace k v).valuation k).pos_iff.2 y0)).1 h2)⟩
  · rintro ⟨y0, h1⟩
    exact ⟨y0, h1.le, by rw [h1, inv_one]⟩

end ArtinGaloisProofs.RayClassCharacter
