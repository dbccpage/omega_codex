import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F

def FontaineMazurSystemOddPrimeRank : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F]
  (φ₀ : Qb →+* ℂ) (r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)) (H : Ideal Zb → Qb[X]) (B : Finset ℕ)
  (p : ℕ) [Fact p.Prime] (ιp : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (a : ℕ),
  (∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal F) (r l ι)) →
  (∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → Off B P → (l : Zb) ∉ P →
    UnramifiedWithFrobeniusCharpoly ι F P (r l ι) ((H P).map φ₀)) →
  C < p → Odd a → Nat.Coprime a n → ¬ p ^ a ≡ 1 [MOD n] →
  n * n < (Gal (cyc p)).relIndex (Gal F) →
  (∀ g ∈ Gal F, (red (r p ιp) g).val.trace ^ (p ^ a) = (red (r p ιp) g).val.trace) →
  PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen (r p ιp)) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P (r p ιp) ∧ PadicHodge.D.dR n p F P (r p ιp) μ) →
  PolarisedDeformation.Big F (red (r p ιp)) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ιp μ π ∧ ∀ (l : ℕ) [Fact l.Prime] ι, PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) (r l ι)
end DworkFamily.X
