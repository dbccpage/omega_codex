import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CoverCount

def CoverZeroCount : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∃ z₀ : ℕ,
  ∀ n : ℕ, 2 ≤ n → ∀ (j : ℕ) (A : T.M), ∀ f ∈ T.Sec (k0 K k Ω) n A, T.IsFixedOverSubfield (k0 K k Ω) A → f ≠ 0 →
    ¬ p ∣ j → n + 2 ≤ j ^ 2 → ∃ d r : ℕ,
      Set.ncard {x : T.TorsionQuotient (j ^ 2) | f ((Quotient.out x : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0} ≤ d ∧
      2 * d * j ^ 4 = n * z₀ * r ∧ r ≤ j ^ (4 * C.g)

end CoverCount

theorem jacobian_zero_count_of_cover_count (hYc : CoverCount.CoverZeroCount) : CzJ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hT
  obtain ⟨z₀, hz⟩ := hYc p K k Ω hp hU C hC T hJ hT
  intro n hn
  refine ⟨n * z₀, fun j A f hf hA hf0 hpj hj => ?_⟩
  obtain ⟨d, r, h1, h2, h3⟩ := hz n hn j A f hf hA hf0 hpj hj
  calc _ ≤ d * j ^ 4 := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * j ^ 4 := by nlinarith [Nat.zero_le (d * j ^ 4)]
    _ = n * z₀ * r := h2
    _ ≤ n * z₀ * j ^ (4 * C.g) := Nat.mul_le_mul_left _ h3

end PadicSections.G.Mv
