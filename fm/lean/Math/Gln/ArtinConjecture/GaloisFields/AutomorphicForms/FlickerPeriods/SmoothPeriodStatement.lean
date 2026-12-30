import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ComplexComponent
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer

def SmoothVectorNonzeroPeriod : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ →
    (∀ u : (RamanujanSelberg.Ad k)ˣ, c u.val = u.val → ∀ x, f.φ (RamanujanSelberg.blockScalarDiagonal f.n u * x) = f.φ x) →
    (∃ y, ArtinGalois.AutomorphicHeckeAnalysis.Cd.Per c f.n fun x => f.φ (x * y)) →
    ∀ (e : RamanujanSelberg.G k f.n ≃ₜ* RamanujanSelberg.GK k f.n) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)), RamanujanSelberg.IsAdelicModelComparison e → π.Unitary → RamanujanSelberg.Link f.φ π →
      ArtinGalois.AutomorphyLiftingGlobalData.Rel e f.φ π → AutomorphicRepresentationsGL.Cen π.1 0 → ∃ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ ∧ ArtinGalois.AutomorphicHeckeAnalysis.Cd.Per c f.n fun x => ψ (e x)

def PerMove : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ (n : ℕ) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → RamanujanSelberg.IsAdelicModelComparison e →
    ∃ E : CMBaseChange.Emb (maximalRealSubfield k) k, ∀ ψ : RamanujanSelberg.GK k n → ℂ, Continuous ψ →
      ArtinGalois.AutomorphicHeckeAnalysis.Cd.Per c n (fun x => ψ (e x)) →
      ∃ (μ₁ : MeasureTheory.Measure (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n)))
        (D₁ : Set (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n))), μ₁.IsHaarMeasure ∧
        SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin n)) D₁ μ₁ ∧ ∫ g in D₁, ψ (E.ι g.1) ∂μ₁ ≠ 0

def PeriodTransferOfSmoothing : Prop := SmoothVectorNonzeroPeriod → PerMove → ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces.XBr

end ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer
