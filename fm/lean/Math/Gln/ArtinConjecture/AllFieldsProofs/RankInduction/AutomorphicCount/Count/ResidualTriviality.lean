import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualChebotarev.Reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def ReductionTrivialCyclotomic : Prop := ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ArtinGalois.Data.RedIs (adjoinPthRootsOfUnity p k) r fun _ => (Polynomial.X - 1) ^ C.N

theorem reductionTrivialCyclotomic_holds : ReductionTrivialCyclotomic (p := p) := by
  intro C k _ _ w ι Tw g₁ e t f _ hG h r hbel
  exact ArtinAllFieldsProofs.CyclotomicChebotarevSplit.red_of C k ι C.b Tw e t f hG.mem hG.cong.split h rfl r hbel

end ArtinAllFieldsProofs.EligibleFormCount.Count
