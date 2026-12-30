import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.ArtinTwist
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Nonvanishing
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

@[reducible] def sys : Sys p C where
  toPreSys := P.pre
  isForm := P.isForm
  congr := P.z_congr
  H_ne := P.H_ne
  H_root := P.H_root
  norm a b c x _ := P.norm a b c x
  hol := P.hol
  artin := P.artin
  conj := P.conj
  ne_zero := P.ne_zero
  boundary t ok w gal _ hv ns _ _ _ _ hx _ hy ty h := P.boundary t ok w gal.1 hv ns (fun i => (hx i).2) hy ty fun ψ y θ => h _ ψ y θ t.level subset_rfl

end ArtinSoluble.L.Purity₂.Mod.Point
