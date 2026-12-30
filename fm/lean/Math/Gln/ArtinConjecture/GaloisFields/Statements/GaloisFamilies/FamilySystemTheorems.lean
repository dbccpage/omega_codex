import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtensionData
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly
def N_K_sk : Prop := ∀ [ArtinGalois.Fam.CanP], K_sk
def N_K_coord : Prop := ∀ [ArtinGalois.Fam.CanP], K_coord
def N_K_fam : Prop := ∀ [ArtinGalois.Fam.CanP], K_fam
def N_K_ax : Prop := ∀ [ArtinGalois.Fam.CanP], K_ax
def CoefficientEnlargementAll : Prop := ∀ [ArtinGalois.Fam.CanP], CoefficientEnlargement
def FamilyBaseChangeExistsUniqueAll : Prop := ∀ [ArtinGalois.Fam.CanP], FamilyBaseChangeExistsUnique
def FamilySystemExistsAll : Prop := ∀ [ArtinGalois.Fam.CanP], FamilySystemExists
def N_K_l1 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l1
def N_K_l2 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l2
def N_K_l3 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l3
def N_K_l4 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l4
def N_K_l5 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l5
def N_K_l6 : Prop := ∀ [ArtinGalois.Fam.CanP], K_l6
def N_K_out : Prop := ∀ [ArtinGalois.Fam.CanP], K_out
def N_K_top : Prop := ∀ [ArtinGalois.Fam.CanP], K_top
def N_CycJoin : Prop := ∀ [ArtinGalois.Fam.CanP], CycJoin
end ArtinGalois.ReciprocityTheoremAssembly
