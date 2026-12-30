import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.Main
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}

theorem Sys.GenericKuriharaRelation₂.tie_of_genericKuriharaRelation [IsDomain Λ] {θ : Sys D Λ} {ρ} (h : θ.GenericKuriharaRelation₂ ρ) (hρ : IsDet ρ θ.H) : θ.KuriharaIdentity ρ := (PluckerCone.torusGaloisFormMatrix_of_genericKuriharaRelation h).tie_of_torusGaloisFormMatrix hρ

end ArtinSoluble.L.Rep
