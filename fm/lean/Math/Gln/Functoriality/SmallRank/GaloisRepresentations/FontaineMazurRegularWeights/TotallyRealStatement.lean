import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def FontaineMazurTotallyRealOddPrimeRank : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (χ : G → (Ol p)ˣ) (μ : HodgeTateWeightFamily p), C < p → TR F →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → IsRep (Gal F) (PolarisedDeformation.c1 χ) →
  (∀ g ∈ Gal F, (gen r g).val.trace = ((χ g : Ol p) : Ql p) * (gen r g⁻¹).val.trace) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ (π : Cusp F (Fin n)) (k : ℤ), π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι k r
def FontaineMazurTotallyRealCyclotomic : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p → TR F →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r →
  (∀ g ∈ Gal F, eps p g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ (π : Cusp F (Fin n)) (k : ℤ), π.Unitary ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι k r
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def SymPol {p n : ℕ} [Fact p.Prime] (F : Fld) (r : Rep n (Ol p)) : Prop :=
  ∀ c ∈ Gal (PolarisedDeformation.kp F), PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ A : GL (Fin n) (Ql p),
    (∀ g ∈ Gal F, eps p g ^ (n - 1) • ((gen r (c * g * c⁻¹)).val * A.val * (gen r g).valᵀ) = A.val) →
      A.valᵀ = A.val
def FontaineMazurRankAtLeastThree : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (Even n → SymPol F r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r
end DworkFamily
end
end
