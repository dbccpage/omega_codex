import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.MinimalKType
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGalois.CochainHighestWeightDetection
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def LocLine (N : ℕ) {d d' : ℕ} (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) (p0 : Finset (Sy.ιP N) × (Fin d × Fin d'))
    (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) : Prop :=
  (∀ x ∈ c.RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → N * (N - 1) / 2 ≤ p.1.card) ∧
  ∀ x ∈ c.RelativeLieCochains (LocalHarmonicAnalysis.ur Y), (∀ p, p.1.card ≠ N * (N - 1) / 2 → x p = 0) → x p0 = 0 → x = 0
def BottomCochainIndexDetection : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ)
  (s : ℝ) (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')), Antitone a → Antitone b → DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' →
  (∀ g, c.W g = ((‖g.val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))) →
  (∀ j, (a j + b j.rev : ℝ) = s) → ∃ p0 : Finset (Sy.ιP N) × (Fin d × Fin d'),
    ∀ (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E), u₀ ≠ 0 → AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀)
      (Finset.univ.val.map fun j : Fin N => (b j.rev - a j - ((N : ℤ) - 1 - 2 * j), (0 : ℂ))) →
    ∀ x ∈ c.RelativeLieCochains (LocalHarmonicAnalysis.ur Y), (∀ p, p.1.card ≠ N * (N - 1) / 2 → x p = 0) → x p0 = 0 → x = 0
def HarmonicCochainLocalIndex : Prop := ArtinGalois.ArchimedeanStandardDatum.ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ i, ∃ p0 : Finset (Sy.ιP (n + 1)) × ArtinGalois.ArchimedeanStandardDatum.fN l i,
  ∀ Zs Pi y (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)) (Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)), u.d.cor Zs Pi → y ≠ 0 →
    (∀ p, u.i y p ∈ Zs) → IsArchComponent u.d.g X Zs → OccursAlongFactor₂ X i Y → LocLine (n + 1) (u.c i) p0 Y
def CochainSurvivesIntertwinerAdjoint : Prop := ArtinGalois.ArchimedeanStandardDatum.ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ Zs Pi y, u.d.cor Zs Pi → y ≠ 0 → (∀ p, u.i y p ∈ Zs) →
  ∃ (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)) (T : X.E →L[ℂ] u.d.g.π.E), T ∈ BoundedIntertwiners X u.d.g.π u.d.g.j1 ∧ (∀ v, T v ∈ Zs) ∧
    IsArchComponent u.d.g X Zs ∧ (fun p => adjoint T (u.i y p)) ∈ u.w.RelativeLieCochains (LocalHarmonicAnalysis.ur X) ∧ (fun p => adjoint T (u.i y p)) ≠ 0
def GluedIndexDetectsDegree : Prop := ArtinGalois.ArchimedeanStandardDatum.ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ p0l : ∀ i, Finset (Sy.ιP (n + 1)) × ArtinGalois.ArchimedeanStandardDatum.fN l i,
  ∃ p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN E n) × ArtinGalois.ArchimedeanStandardDatum.δN l, ∀ X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n),
    (∀ i, ∃ Y, OccursAlongFactor₂ X i Y) → (∀ i Y, OccursAlongFactor₂ X i Y → LocLine (n + 1) (u.c i) (p0l i) Y) →
    ∀ x ∈ u.w.RelativeLieCochains (LocalHarmonicAnalysis.ur X), (∀ p, p.1.card ≠ AutomorphicCohomology.cohomologyBottomDegree E (n + 1) → x p = 0) → x p0 = 0 → x = 0
def LocXOf : Prop := BottomCochainIndexDetection → ArtinGalois.ArchimedeanStandardDatum.WtN → HarmonicCochainLocalIndex
def HighestWeightOfLocalProduct : Prop := CochainSurvivesIntertwinerAdjoint → HarmonicCochainLocalIndex → GluedIndexDetectsDegree → ArtinGalois.HarmonicCochainModel.IndexDetectsCochain
end ArtinGalois.CochainHighestWeightDetection
