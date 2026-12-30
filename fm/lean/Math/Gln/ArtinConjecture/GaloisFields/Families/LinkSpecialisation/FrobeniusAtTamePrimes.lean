import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.Main
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.SplitFrobeniusReindexing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LevelField

set_option autoImplicit false

open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces
open ArtinGalois.Data ArtinGalois.Newton

def TameEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : DworkFamily.St.Fld) [NumberField F] (P : Ideal DworkFamily.St.Zb), P.IsMaximal →
  (p : DworkFamily.St.Zb) ∉ P → ∃ τ, TameGen p F P τ

theorem qEx (hT : TameEx) : QEx := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 _ hcyc
  have hfr : ∀ (g : d11.gs) (m : ℕ), ∃ f, DworkFamily.St.IsFrob d9.F (d11.q g m) f := fun g m =>
    ArtinGaloisProofs.rks_one.frobEx_holds d9.F (d11.q g m) (d11.frob g g.2 m).1
  have hta : ∀ (g : d11.gs) (m : ℕ), ∃ τ, TameGen p d9.F (d11.q g m) τ := fun g m =>
    hT p d9.F _ (d11.frob g g.2 m).1 (d11.frob g g.2 m).2.1
  choose fr hfr using hfr
  choose ta hta using hta
  refine ⟨fun m => ⟨fun g => d11.q g m, fun g => (fr g m)⁻¹, fun g => ta g m⟩, fun m g => rfl, fun m => ?_⟩
  refine ⟨fun i => ⟨(d11.frob i i.2 m).1, (d11.frob i i.2 m).2.1⟩, fun i j hs => ?_, fun i => ?_,
    fun i => hta i m, fun i => ?_⟩
  · obtain ⟨g, hg, he⟩ := hs
    have h := ArtinGaloisProofs.PolarizedExtensionReduction.samePl_smul hg (d11.q i m)
    rw [← he] at h
    exact Subtype.ext (d11.dist j j.2 i i.2 m m h).1.symm
  · show DworkFamily.St.IsFrob d9.F (d11.q i m) ((fr i m)⁻¹)⁻¹
    rw [inv_inv]
    exact hfr i m
  · refine ArtinGaloisProofs.AdjointCocycleLevel.norm_modEq m (d11.frob i i.2 m).1 (d11.frob i i.2 m).2.1 (hfr i m) ?_
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.2 fun x hx => ?_
    have hxF : x ∈ d11.Fn m := d11.big m (le_sup_right (a := d9.K ⊔ sqrtF (d2.l1 : ℚ)) hx)
    have h1 := (d11.frob i i.2 m).2.2 (fr i m) (hfr i m) x hxF
    have h2 : (i : DworkFamily.St.AbsGaloisRat) x = x := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (hcyc i i.2 m) x hx
    rw [h2] at h1
    have h3 := congrArg (fr i m) h1
    simpa using h3.symm

end ArtinGaloisProofs.TamePointReduction
