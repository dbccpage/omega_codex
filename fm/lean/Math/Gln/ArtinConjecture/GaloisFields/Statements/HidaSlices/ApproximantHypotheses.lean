import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangePoints
set_option autoImplicit false
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.ApproximantBaseChange
def ApprExN : Prop := ∀ [CanP], ArtinGalois.ZV.ApprExC
def ApproximantFormsAll : Prop := ∀ [CanP], ArtinGalois.ZV.ApproximantEulerConvergence
def BaseChangeFormAll : Prop := ∀ [CanP], ArtinGalois.ZV.CuspidalBaseChangeIsForm
def BaseChangeConverseAll : Prop := ∀ [CanP], ArtinGalois.BaseChangeFormConverse.BaseChangeConverse
def CenExN : Prop := ∀ [CanP], ArtinGalois.ZV.CenEx
def HidaExtN : Prop := ∀ [CanP], ArtinGalois.LevelBaseChangePoints.HidaExt
end ArtinGalois.ApproximantBaseChange
