import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.EtaleTransport
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.SpecialPrimeStatements
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r14_t
open ArtinGalois.ReciprocityTheoremAssembly

theorem diag_surj (O : Type) [CommRing O] (m f : ℕ) [NeZero f] : Function.Surjective (ArtinGalois.FA.diag O m f) := by
  intro x
  refine ⟨MvPowerSeries.rename (fun i : Fin m => (i, (0 : ZMod f))) x, ?_⟩
  simp only [ArtinGalois.FA.diag]
  rw [MvPowerSeries.rename_rename]
  exact MvPowerSeries.rename_id_apply x

theorem spq {O : Type} [CommRing O] [IsLocalRing O] (m f : ℕ) [NeZero f] (𝔮 : Ideal (MvPowerSeries (Fin m) O))
    (J : Set (Fin m)) (h : 𝔮 = (maximalIdeal O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J)) :
    ArtinGalois.FA.SpQ O m f (𝔮.comap (ArtinGalois.FA.diag O m f).toRingHom) := by
  refine ⟨J, ?_⟩
  have hA : 𝔮 = ((maximalIdeal O).map (MvPowerSeries.C : O →+* ArtinGalois.FA.B0 O m f) ⊔
      Ideal.span ((fun i => (MvPowerSeries.X (i, 0) : ArtinGalois.FA.B0 O m f)) '' J)).map (ArtinGalois.FA.diag O m f).toRingHom := by
    rw [h, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_image]
    congr 2
    · congr 1; ext x : 1; simp [ArtinGalois.FA.diag]
    · congr 1; ext i : 1; simp [ArtinGalois.FA.diag]
  rw [hA, Ideal.comap_map_of_surjective (ArtinGalois.FA.diag O m f).toRingHom (diag_surj O m f), ← RingHom.ker_eq_comap_bot]
  have : RingHom.ker (ArtinGalois.FA.diag O m f).toRingHom = RingHom.ker (ArtinGalois.FA.diag O m f) := rfl
  rw [this, sup_comm, sup_assoc]

end ArtinGaloisProofs.r14_t
