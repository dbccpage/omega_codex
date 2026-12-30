import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def FontaineMazurPrimeRank₂ : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)), C < p →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r
end DworkFamily
