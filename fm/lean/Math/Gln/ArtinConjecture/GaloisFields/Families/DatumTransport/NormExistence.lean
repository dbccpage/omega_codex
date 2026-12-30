import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.NormOnUnits
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rks_nu
open ArtinGalois.Fam (Base Datum Dg)
variable {B : Base} {D D' : Datum B}

def fiberSumHom (ρ : Fin D'.r → Fin D.r) : Dg D' →* Dg D :=
  AddMonoidHom.toMultiplicative
    { toFun := fun z i => ∑ i' with ρ i' = i, z i'
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [Finset.sum_add_distrib] }

theorem continuous_fiberSumHom (ρ : Fin D'.r → Fin D.r) : Continuous (fiberSumHom (D := D) (D' := D') ρ) :=
  by
  refine continuous_pi fun i => ?_
  change Continuous fun z : Fin D'.r → ℤ_[B.p] => ∑ i' with ρ i' = i, z i'
  exact continuous_finsetSum _ fun i' _ => continuous_apply i'

end ArtinGaloisProofs.rks_nu

theorem ArtinGaloisProofs.rk_sk.nuEx_holds : ArtinGaloisProofs.rk_sk.NuEx := by
  unfold ArtinGaloisProofs.rk_sk.NuEx
  intro B D D' hF ρ
  refine ⟨(ArtinGaloisProofs.rks_nu.nuW hF).prodMap (ArtinGaloisProofs.rks_nu.fiberSumHom ρ),
    (ArtinGaloisProofs.rks_nu.continuous_nuW hF).prodMap (ArtinGaloisProofs.rks_nu.continuous_fiberSumHom ρ), ?_, ?_⟩
  · intro v' v e he x' x hx
    refine Prod.ext ?_ (map_one (ArtinGaloisProofs.rks_nu.fiberSumHom ρ))
    show QuotientGroup.mk (ArtinGaloisProofs.rks_nu.Phi hF (ArtinGalois.Fam.atv v' x')) = QuotientGroup.mk (ArtinGalois.Fam.atv v x)
    rw [ArtinGaloisProofs.rks_nu.Phi_localUnit, ArtinGaloisProofs.rks_nu.psi_spec hF v' v e he x' x hx]
  · intro z
    exact Prod.ext (map_one (ArtinGaloisProofs.rks_nu.nuW hF)) rfl
