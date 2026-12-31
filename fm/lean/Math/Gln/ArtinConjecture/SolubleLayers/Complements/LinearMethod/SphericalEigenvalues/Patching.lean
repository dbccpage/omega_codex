import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyPatching
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
open Filter
namespace ArtinSoluble.L.PatchedFamilies

theorem patched (hF : Main.FamilyTheorems) {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c} {𝔊 : ArtinGalois.Fam.Loci D c} {φ0} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0} [IsLocalRing 𝓕.HeckeRingScalarExtension]
    {B : Base J.p} {L : LimitField J.p} {X : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension} (fits : B.toZ.Fits) (hX : X.IsClassicalPointFamily 𝓕)
    (max : D.P = ∅ ∧ ∀ u : RamanujanSelberg.Pl D.F, ↑J.p ∈ u.asIdeal → ¬ D.nn ≤ u.asIdeal) {W} (Y : Fam.Forms B W L 𝓕.HeckeRingScalarExtension) (sub : Y.pts ⊆ X.pts) (e : Y.π = X.π) :
    Y.Patched X.S₀ := by
  obtain ⟨W, C, sp, rfl⟩ := 𝓕.can
  obtain ⟨Λ, -⟩ := Partner.latF J B.toZ D c W ⟨fits.1, fits.2⟩
  refine ⟨PatchedComplexes.geo fits Λ _ 0 (S := {v | v.char = J.p}) (B.toZ.isModulus false ((IntermediateField.fixingSubgroup_antitone D.hEK).trans fits.E.ge)
    ⟨fun _ _ _ h => (QPlace.char_smul ..).trans h, (Set.finite_singleton J.p).subset (Set.image_subset_iff.2 fun _ => id)⟩ fun _ => id), fun S T mod le => ?_⟩
  obtain ⟨j, _, Lv, y, ej, occ, val⟩ := PatchedComplexes.complexes hF Fam.Partner.moreF Partner.levF fits sp Λ (Mx := {v | v.char = J.p})
    (fun v (h : _ = _) => ⟨h, fun u e => ⟨by simp [max.1], max.2 u (by rw [← e, Ideal.mem_comap, map_natCast, ← h]; exact v.char_mem)⟩⟩)
    Fam.Partner.arch hX (.of_forall mod) le
  rw [← e] at occ val
  exact ⟨fun m => C.loci.rk (j m), j, Lv, (y ·.1), ej, fun x => occ x.1 (sub x.2), fun e s => (val e s).imp fun _ h x => h x.1 (sub x.2)⟩

end ArtinSoluble.L.PatchedFamilies
