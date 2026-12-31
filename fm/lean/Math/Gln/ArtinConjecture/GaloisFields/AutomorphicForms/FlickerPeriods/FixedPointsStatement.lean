import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.SmoothPeriodStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open MeasureTheory Topology NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints

def Φ {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ} (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n)
    (E : CMBaseChange.Emb (maximalRealSubfield k) k) : AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n) →* RamanujanSelberg.G k n :=
  e.symm.toMonoidHom.comp (E.ι.comp (AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n)).subtype)

def Pts : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ (n : ℕ) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → RamanujanSelberg.IsAdelicModelComparison e →
    ∃ E : CMBaseChange.Emb (maximalRealSubfield k) k, IsClosedEmbedding (Φ e E) ∧
      Set.range (Φ e E) = ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n ∧
      Φ e E '' (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin n) : Set _) = (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n : Set (RamanujanSelberg.G k n))

def PerMoveOf : Prop := Pts → ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.PerMove

end ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints
