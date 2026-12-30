import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.Main.LayerFamilies.CoherentLayers
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Main LayerFamilies Polynomial
open ArtinGalois.Fam (DatumLiesOver IsFamilyBaseChangeMap)
open FrobeniusInertiaGalois₂ (Gal Gal_anti)
open Lines (inK inK_of_mem)
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G G' : Ground Δ c} {Bl : Base B.p} (M : Model G Bl) (M' : Model G' Bl)

namespace Down
variable (d : Down G G')
include d

end Down

variable (cl : CrystallineBoundaryPoints.Claims Δ) (low : G.D.F = Δ.d9.F)
include cl low

theorem exists_tower (hF : FamilyTheorems) (hc : Δ.Large c) : ∃ T : {F // Relation.ReflTransGen D.IsStep M.S.F F} → Ground Δ c,
    (∀ L (M' : Model (T L) Bl), M'.S.F = L) ∧ (∀ L, Nonempty (DatumLiesOver G.D (T L).D)) ∧ ∀ L L', L' ≤ L → Nonempty (DatumLiesOver (T L).D (T L').D) := by
  obtain ⟨I, E, hD, all, ov, coh⟩ := Main.Partner.coherent G low
  obtain ⟨τ, H⟩ := exists_hyp M cl low
  have ex (i) : ∃ G : Ground Δ c, G.D = E i := by
    obtain ⟨A, hA, hΩ⟩ := (hF.f0_join B _ _ _ _ _ _ _ _ _ _ Δ.d11 Δ.base).2 _ (hD i)
    have ⟨_, _, _, _, _, s0, ns, neat, _⟩ := hD i
    obtain ⟨φ, hφ, -⟩ := hF.f10_4 B _ A 1 ns neat s0 .one
    have seed : ArtinGalois.Fam.Seed A c φ := ⟨⟨ns, neat⟩, s0, hc.ψ _ A (hD i) hA, hφ⟩
    obtain ⟨𝔊, h𝔊⟩ := hF.complexes B _ c seed.1
    obtain ⟨⟨f⟩, ha⟩ := (hF.f10_1 B _ A c φ seed).2 𝔊 h𝔊
    exact ⟨⟨_, hD i, A, hA, hΩ, 𝔊, φ, seed, f, (ha f).2.1.some⟩, rfl⟩
  choose T hT using ex
  choose k fd le hk reach using fun L : {F // Relation.ReflTransGen D.IsStep M.S.F F} => LayerGroundFields.exists_field (k := G.D.F) M.fits.F L.2
  have sj := toAbsGaloisRat_surjective (p := B.p)
  choose i hi using fun L => all (k L) (LayerGroundFields.ground_of_reach (by simpa only [sup_of_le_right (le L), ← low] using reach L G.D.F inferInstance le_rfl)
    (BoundaryDataConstruction.le_of_gal (sj.forall.2 fun g h => (hk L g).1 ((H.omega_le L.2).2 g h))))
  refine ⟨fun L => T (i L), fun L M' => SetLike.ext fun g => by rw [M'.fits.F, hT, hi, hk]; rfl, fun L => by rw [hT]; exact ov _, fun L L' h => ?_⟩
  have l : k L ≤ k L' := BoundaryDataConstruction.le_of_gal (sj.forall.2 fun g a => (hk L g).1 (h ((hk L' g).2 a)))
  rw [hT, hT]
  exact coh (i L) (i L') (by simpa only [hi, sup_of_le_right l] using reach L' _ (fd L) (le L))

end ArtinSoluble.L.Crys.CrystallineJets
