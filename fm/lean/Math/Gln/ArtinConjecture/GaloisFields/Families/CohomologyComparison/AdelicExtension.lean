import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.GaloisRestrictionBijective
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

theorem gRes_bij {B : Base} (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) : Function.Bijective (gRes D γ hγ) :=
  Algebra.IsAlgebraic.algHom_bijective (gRes D γ hγ).toRatAlgHom

def gEq {B : Base} (D : Datum B) (γ : AbsGaloisRat) (hγ : GalK D γ) : D.K ≃+* D.K :=
  RingEquiv.ofBijective (gRes D γ hγ) (gRes_bij D γ hγ)

end ArtinGaloisProofs.GaloisRestrictionBijective

theorem ArtinGalois.Fam.adUniqEx_holds : ArtinGalois.Fam.AdUniqEx := by
  unfold ArtinGalois.Fam.AdUniqEx
  intro B D γ hγ
  refine ⟨⟨AutomorphicRepresentationsGL.finiteAdeleRingEquiv (ArtinGaloisProofs.GaloisRestrictionBijective.gEq D γ hγ), fun x => AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap x, AutomorphicRepresentationsGL.continuous_finiteAdeleTransport⟩, ?_⟩
  rintro a a' ⟨h1, c1⟩ ⟨h2, c2⟩
  exact RingEquiv.ext (congrFun (AutomorphicRepresentationsGL.ring_ext (K := D.K) c1 c2 fun x => by rw [h1, h2]))
