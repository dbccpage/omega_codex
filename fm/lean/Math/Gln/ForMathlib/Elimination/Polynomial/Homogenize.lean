import Gln.ForMathlib.Elimination.Polynomial.Ball
import Gln.ForMathlib.Polynomial.Homogeneous.Homogenize
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

namespace Size

variable {R ι τ : Type*} [CommRing R] {g g' : ℕ} {S : Set R} {P : MvPolynomial τ R}

theorem homogeneousComponent_mem_smallPolysOver [Fintype τ] {σ : GrowthScale} {s : ℕ}
    (hτ : Fintype.card τ ≤ σ s)
    (hP : P ∈ smallPolysOver (σ s) S τ) (e : ℕ) :
    homogeneousComponent e P ∈ smallPolysOver (σ (s + 2)) S τ := by
  refine mem_smallPolysOver_of_coeff hτ
    (le_trans ?_ (totalDegree_le_of_mem_smallPolysOver hP)) fun m ↦ ?_
  · exact totalDegree_le_of_support_subset (by simp [support_homogeneousComponent])
  · simp [coeff_homogeneousComponent, ite_mem, coeff_mem_smallPolyValues hP,
      zero_mem_smallPolyValues]

theorem homogenize_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (b : ι) (ν : τ → ι) :
    homogenize b ν g P ∈ smallPolysOver (2 * g) S ι := by
  let A := MvPolynomial ι R
  let φ := IsScalarTower.toAlgHom R A (Localization.Away (X b : A))
  have injective : Function.Injective φ :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (isRegular_X (n := b)).mem_nonZeroDivisors)
  obtain ⟨u, hu⟩ : ∃ u, u * φ (X b) = 1 :=
    (IsLocalization.Away.algebraMap_isUnit _).exists_left_inv
  have clears (i) : φ (X (ν i)) = φ (X (ν i)) * u * φ (X b) := by
    rw [mul_assoc, hu, mul_one]
  let ψ := aeval (R := R) fun i ↦ φ (X (ν i)) * u
  let G := φ '' (C '' S ∪ Set.range X)
  have generator (o) : IsSignedMonomialSum G 1 2 (φ (X o)) :=
    .mono (.of_mem ⟨_, .inr ⟨o, rfl⟩, rfl⟩) le_rfl one_le_two
  have multiples : ∀ y ∈ C '' S ∪ Set.range X, IsSignedMonomialSum G 1 2 (φ (X b) * ψ y) := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact .mul_left ⟨_, .inr ⟨b, rfl⟩, rfl⟩
        (.of_mem ⟨C c, .inl ⟨c, hc, rfl⟩, by rw [algHom_C, algHom_C]⟩)
    · rw [aeval_X, mul_comm, ← clears]
      exact generator _
  have form : φ (homogenize b ν g P) = φ (X b) ^ g * ψ P := by
    conv_lhs => rw [aeval_unique φ]
    exact aeval_homogenize (totalDegree_le_of_mem_smallPolysOver hP) clears
  have small : φ (homogenize b ν g P) ∈ smallPolyValues (2 * g) G := by
    rw [form]
    exact (hP.pow_mul_map ψ (generator b) multiples).mem_smallPolyValues
      (by grw [one_pow, mul_one, two_mul, ← le_self_add]) (mul_comm ..).le
  exact injective.mem_set_image.1 ((image_smallPolyValues φ.toRingHom).ge small)

end Size
