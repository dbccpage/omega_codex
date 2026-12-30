import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceDefs
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.EqualCountDefs
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.GenusPreserved
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.AlgebraicNumbers.PadicEmbeddingValuationRing

noncomputable section

namespace PadicSections
namespace G

open B

theorem setOf_fixed_valuationSubring_eq_image_galoisFixedPlaces {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E]
    [Algebra F E] [Algebra K E] (hKE : ∀ c : K, algebraMap K E c = algebraMap F E (algebraMap K F c))
    (γ : E ≃ₐ[F] E) :
    {v : ValuationSubring E | v ≠ ⊤ ∧ (∀ c : K, algebraMap F E (algebraMap K F c) ∈ v) ∧
        ∀ a, γ a ∈ v ↔ a ∈ v} =
      Subtype.val '' galoisFixedPlaces (K := K) γ := by
  ext v
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨v, fun c => by rw [hKE]; exact h2 c, h1⟩, h3, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.2.2, fun c => by rw [← hKE]; exact P.2.1 c, hP⟩

theorem natCast_ne_zero_and_residueField_natCast_ne_zero {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    {k₁ : Type} [Field k₁] [CharP k₁ p] (O : ValuationSubring k₁) :
    (l : k₁) ≠ 0 ∧ (l : IsLocalRing.ResidueField O) ≠ 0 := by
  have hc : Nat.Coprime p l := (Nat.coprime_primes hp hl).2 hpl
  have key := Nat.gcd_eq_gcd_ab p l
  rw [hc.gcd_eq_one] at key
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key2 := congrArg (Int.cast : ℤ → k₁) key
    push_cast at key2
    rw [CharP.cast_eq_zero k₁ p, h] at key2
    simp at key2
  · have hpO : (p : O) = 0 := Subtype.ext (by simp)
    have hp0 : (p : IsLocalRing.ResidueField O) = 0 := by
      rw [← map_natCast (IsLocalRing.residue O), hpO, map_zero]
    have key2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) key
    push_cast at key2
    rw [hp0, h] at key2
    simp at key2

end G
end PadicSections
