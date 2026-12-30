import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.HighestWeightLocal
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
set_option autoImplicit false
open scoped Matrix Kronecker Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGalois.CochainHighestWeightDetection
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.ComplexPlaceStatements
def k0 {N : ℕ} (a b : Fin N → ℤ) (j : Fin N) : ℤ := b j.rev - a j - ((N : ℤ) - 1 - 2 * j)
def FrobeniusReciprocityCochains : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ))
  (u₀ : Y.E) (k : Fin N → ℤ), u₀ ≠ 0 →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) →
  (∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), F κ = c.W κ p q) →
  ∃ ev : Y.E →ₗ[ℂ] ℂ, ∀ x ∈ c.RelativeLieCochains (ur Y), HasTorusWeight c k (fun p => ev (x p)) ∧ ((fun p => ev (x p)) = 0 → x = 0)
def WtOne : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ)
  (s : ℝ) (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')), Antitone a → Antitone b → DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' → IsTensorCoefficientSystem ξ ξ' s c →
  (∀ j, (a j + b j.rev : ℝ) = s) → ∃ p0 : Finset (Sy.ιP N) × (Fin d × Fin d'),
    ∀ v, HasTorusWeight c (k0 a b) v → (∀ q, q.1.card ≠ N * (N - 1) / 2 → v q = 0) → v p0 = 0 → v = 0
def ProdDeg : Prop := ArtinGalois.ArchimedeanStandardDatum.ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n), (∀ i, ∃ Y, OccursAlongFactor₂ X i Y) →
  (∀ i Y, OccursAlongFactor₂ X i Y → ∀ x ∈ (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → (n + 1) * (n + 1 - 1) / 2 ≤ p.1.card) →
  ∀ x ∈ u.w.RelativeLieCochains (LocalHarmonicAnalysis.ur X), ∀ p, x p ≠ 0 → ∀ i, (n + 1) * (n + 1 - 1) / 2 ≤ (p.1.filter fun q => (ofLex q).1 = i).card
def IndexDetectionOfFrobenius : Prop := FrobeniusReciprocityCochains → WtOne → BottomCochainIndexDetection
def ProdKOf : Prop := ProdDeg → GluedIndexDetectsDegree
end ArtinGalois.CochainHighestWeightDetection
