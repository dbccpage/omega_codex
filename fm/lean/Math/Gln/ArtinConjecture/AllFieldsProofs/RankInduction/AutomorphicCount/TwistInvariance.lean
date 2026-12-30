import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e1b {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hp : p < C.N) (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form k) (r : DworkFamily.St.Rep p C.N) (χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ)
    (hL : Linked C k w ι f r) (hχ : TwChar C k r χ) : Twisted C k w r (twist r χ) := by
  refine ⟨ArtinAllFieldsProofs.TwistedDualRep.isRep (ArtinAllFieldsProofs.TwistedDualRep.Main.isRep' hL.rank hL.bel) hχ.mul hχ.cont, fun P hP np => ?_,
    ArtinAllFieldsProofs.TwistedDualRep.Main.dual hL hχ, ArtinAllFieldsProofs.TwistedDualRep.redIs ?_ hχ.prop hL.red, ArtinAllFieldsProofs.TwistedDualRep.Main.ord hL hχ,
    ArtinAllFieldsProofs.TwistedDualRep.Main.v1 hL hχ, χ, 1, ?_⟩
  · exact ArtinAllFieldsProofs.TwistedDualRep.unrAt (ArtinAllFieldsProofs.TwistedDualRep.UnramifiedAwayFromP.linked hL.rank hL.bel hL.unr P hP np) (hχ.unr P hP np)
  · exact IntermediateField.fixingSubgroup_le le_sup_left
  · obtain ⟨m, hm, hfin⟩ := hχ.fin
    exact ⟨m, hm, hfin, fun g _ => by rw [ArtinAllFieldsProofs.TwistedDualRep.twist_val, inv_one, Units.val_one, one_mul, mul_one]⟩

end ArtinAllFieldsProofs.EligibleFormCount
