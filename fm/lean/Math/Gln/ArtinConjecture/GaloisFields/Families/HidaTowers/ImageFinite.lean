import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.PushforwardFinite
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.CoefficientChangeFinite
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.LimitPushforward
set_option autoImplicit false

open ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGaloisProofs.TowerImageFiniteness

theorem ArtinGalois.ReachedDataRamification.towImFin_holds : ArtinGalois.ReachedDataRamification.TowImFin := by
  unfold ArtinGalois.ReachedDataRamification.TowImFin
  intro p _ B star Mx G 𝒯 W' W _ _ _ _ _ _ ν Bc hB e hν hs _ hker htr _ Φ hΦ
  have hW : WittSubring p ≤ Bc := (Wr_le_OW (G := G)).trans hB
  refine finite_of_range Φ ((Iwasawa.mapCoeff W (Subring.inclusion hW)).comp (Iwasawa.push (WittSubring p) ν).toRingHom)
    (RingHom.Finite.comp (mapCoeff_finite G.isO Bc hW (hs.imp fun _ h => h.2) W) (push_finite p ν hν)) fun z => ?_
  exact ⟨_, phi_eq e hker htr ν Bc hB Φ hΦ z⟩

theorem ArtinGalois.HidaExtensionTowerImage.towImFin_holds : ArtinGalois.HidaExtensionTowerImage.TowImFin := by
  unfold ArtinGalois.HidaExtensionTowerImage.TowImFin
  intro p _ B star Mx G 𝒯 W' W _ _ _ _ _ _ ν Bc hB e hν hs _ hker htr _ Φ hΦ
  have hW : WittSubring p ≤ Bc := (Wr_le_OW (G := G)).trans hB
  refine finite_of_range Φ ((Iwasawa.mapCoeff W (Subring.inclusion hW)).comp (Iwasawa.push (WittSubring p) ν).toRingHom)
    (RingHom.Finite.comp (mapCoeff_finite G.isO Bc hW hs W) (push_finite p ν hν)) fun z => ?_
  exact ⟨_, phi_eq e hker htr ν Bc hB Φ hΦ z⟩
