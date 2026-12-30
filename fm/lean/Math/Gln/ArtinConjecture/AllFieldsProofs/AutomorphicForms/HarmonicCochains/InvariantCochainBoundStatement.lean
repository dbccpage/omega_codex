import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity02
set_option autoImplicit false
open scoped Matrix Kronecker Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ThetaMeasures
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.ComplexPlaceStatements

def CoBound : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ)
  (s : ℝ) (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E),
  Antitone a → Antitone b → DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' → IsTensorCoefficientSystem ξ ξ' s c → (∀ j, (a j + b j.rev : ℝ) = s) → u₀ ≠ 0 →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (ArtinGalois.CochainHighestWeightDetection.k0 a b i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) →
  (∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), F κ = c.W κ p q) →
  Module.rank ℂ (c.RelativeLieCochains (ur Y)) ≤ 2 ^ N

end ThetaMeasures
