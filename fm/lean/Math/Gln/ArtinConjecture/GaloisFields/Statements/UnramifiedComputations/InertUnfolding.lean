import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs

def NormalizedInvariantMeasureExists : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k) (Q : QL G) (m : ℕ),
  ∃ μ : Measure (Q.BorelMatrixSpace (m + 1)), Q.SMeas μ ∧ μ {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1

def LangIntegralPoints : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k) (Q : QL G) (m : ℕ)
  (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), Q.InLocalSymmetricSpace s → (∀ i j, ‖s i j‖ ≤ 1) →
    ∃ u : RamanujanSelberg.KO Q.w (m + 1), Q.act 1 u.1.val = s

def InertUnfoldingOfInvariantMeasure : Prop := NormalizedInvariantMeasureExists → LangIntegralPoints → ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InertLocalUnfolding
end ArtinGalois.AutomorphicHeckeAnalysis.InertUnfoldingInvariantMeasure
