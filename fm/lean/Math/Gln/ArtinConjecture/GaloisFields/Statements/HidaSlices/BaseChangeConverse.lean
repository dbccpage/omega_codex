import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeFormConverse
section concl
variable [CanP]
def BaseChangeConverse : Prop := AllSl fun _ D _ A _ _ 𝓕 _ _ _ _ => ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ (R : Reached D A), ∀ᶠ n in NatHyperfilter,
  letI := R.inst n; ∀ π π' : Form, IsOf π (Fs n) → π'.G = Gal (R.F R.m n) → π.IsBC π' →
    ∃ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' ∧ IsOf π' φ'
end concl
def ToralPlacesOfBaseChangeConverse : Prop := ∀ [CanP], ArtinGalois.Fam.BlockPolynomialsStatement → ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → BaseChangeConverse → ArtinGalois.ZV.PlacesToral
end ArtinGalois.BaseChangeFormConverse
