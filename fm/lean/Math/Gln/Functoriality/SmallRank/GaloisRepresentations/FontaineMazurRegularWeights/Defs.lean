import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def IsRegularHodgeTate {p : ℕ} [Fact p.Prime] (n : ℕ) (μ : HodgeTateWeightFamily p) : Prop := ∀ j, (μ j).Nodup ∧ (μ j).card = n
def InfMu {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {n : ℕ} (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p)
    (π : Cusp F (Fin n)) : Prop :=
  ∀ j : Qb →+* Ql p, π.inf (PolarisedDeformation.rsC F (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => ((n : ℂ) - 1) / 2 - (a : ℂ)
def FontaineMazurRegularWeights₂ : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r
end DworkFamily
