import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.PairingDomainIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem rad_holds (hM : ModulusRationalInvariant) : Rad := by
  intro hT hQ K _ _ N X D η' η hD h' h
  refine ⟨fun A hA => ⟨rho, rho_smooth, rho_cpt, ?_⟩, fun A hA => ⟨rho, rho_smooth, rho_cpt, ?_⟩⟩
  · unfold Setup.pair
    refine rad_core X hD (fun z => X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out)) ?_ ?_ ?_
    · intro r hr z hz
      exact top_scale X hr z.1 _ _ _ _ (fun v => h'.scale r hr z.1 hz _ v) (fun v => hA.scale r hr z.1 hz _ v)
    · intro D' hD'
      exact ((hQ K N X D' η' η hD' h' h).2 A hA).1
    · intro D' hD'
      exact ((hQ K N X D η' η hD h' h).2 A hA).2.1 D' hD'
  · unfold Setup.pair
    refine rad_core X hD (fun z => X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out)) ?_ ?_ ?_
    · intro r hr z hz
      exact top_scale X hr z.1 _ _ _ _ (fun v => hA.scale r hr z.1 hz _ v) (fun v => h.scale r hr z.1 hz _ v)
    · intro D' hD'
      exact (hQ K N X D' η' η hD' h' h).1 A hA
    · intro D' hD'
      exact slab_pairing_domain_independent_dual hT hM hQ X D D' η' η hD hD' h' h A hA

end ArtinGaloisProofs.SlabStokes
