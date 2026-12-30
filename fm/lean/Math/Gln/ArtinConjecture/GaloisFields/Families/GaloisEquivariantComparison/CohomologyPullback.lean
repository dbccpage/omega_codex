import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.GroupCohomology
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGaloisProofs.CoefficientTransportOperators
variable {R S G : Type} [CommRing R] [CommRing S] [Group G] {φ : R →+* S} {A : Rep R G} {A' : Rep S G}

theorem groupCohomology_map_fh_comm (T : SL φ A A') (α : G →* G) (a : Rep.res α A ⟶ A) (a' : Rep.res α A' ⟶ A')
    (h : ∀ v : A, T.f (a.hom v) = a'.hom (T.f v)) (n : ℕ) (x : groupCohomology A n) :
    groupCohomology.map α a' n (fh T n x) = fh T n (groupCohomology.map α a n x) := by
  obtain ⟨z, rfl⟩ := pi_surj n x
  have e1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (groupCohomology.cochainsMap α a') n) (fz T n z)
  have e2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (groupCohomology.cochainsMap α a) n) z
  rw [cohomologyTransport_pi]
  refine e1.trans ?_
  refine Eq.trans ?_ (congrArg (fh T n) e2).symm
  refine Eq.trans ?_ (cohomologyTransport_pi T n _).symm
  refine congrArg (groupCohomology.π A' n) ?_
  apply i_inj n
  rw [i_fz]
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (groupCohomology.cochainsMap α a') n) (fz T n z)).trans ?_
  have e3 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (groupCohomology.cochainsMap α a) n) z
  refine Eq.trans ?_ (congrArg (fc T n) e3).symm
  refine funext fun g => ?_
  show a'.hom (groupCohomology.iCocycles A' n (fz T n z) (⇑α ∘ g)) = T.f (a.hom (groupCohomology.iCocycles A n z (⇑α ∘ g)))
  rw [i_fz]
  exact (h _).symm

theorem map_sq {A A' : Rep R G} (Φ : A ⟶ A') (α : G →* G) (a : Rep.res α A ⟶ A) (a' : Rep.res α A' ⟶ A')
    (h : ∀ v : A, Φ.hom (a.hom v) = a'.hom (Φ.hom v)) (n : ℕ) (x : groupCohomology A n) :
    groupCohomology.map α a' n (groupCohomology.map (MonoidHom.id G) Φ n x) =
      groupCohomology.map (MonoidHom.id G) Φ n (groupCohomology.map α a n x) := by
  let T : SL (RingHom.id R) A A' :=
    { f := Φ.hom.toLinearMap.toAddMonoidHom
      sl := fun r v => map_smul Φ.hom.toLinearMap r v
      eq := fun g v => Rep.hom_comm_apply Φ g v }
  have key : ∀ y : groupCohomology A n, groupCohomology.map (MonoidHom.id G) Φ n y = fh T n y := fun y => by
    obtain ⟨z, rfl⟩ := pi_surj n y
    refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (groupCohomology.cochainsMap (MonoidHom.id G) Φ) n) z).trans ?_
    refine Eq.trans ?_ (cohomologyTransport_pi T n z).symm
    refine congrArg (groupCohomology.π A' n) ?_
    apply i_inj n
    rw [i_fz]
    exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (groupCohomology.cochainsMap (MonoidHom.id G) Φ) n) z
  rw [key, key]
  exact groupCohomology_map_fh_comm T α a a' h n x

end ArtinGaloisProofs.NebentypusGaloisInvariance
