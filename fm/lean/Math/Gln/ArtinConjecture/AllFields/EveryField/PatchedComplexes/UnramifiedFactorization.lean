import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.Global
namespace ArtinAllFields.EF.Sh
open ArtinSoluble
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] (fx : IsFixedField F.G)
include fx

theorem fixed_of_closed {H : Subgroup (𝔾 p)} (c : IsClosed (H : Set (𝔾 p))) (u : ∀ w ∉ pPlaces p, w.I ⊓ F.G ≤ H) : IsFixedField H := fun g e =>
  (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, c⟩).ge <| Subgroup.mem_sInf.2 fun M k => by
    have : IsFixedField (OpenSubgroup.mk M k.1).toSubgroup := isFixedField_of_unramOutside fx (Gal.wildLev F).isLevel.1
      (fun w m => ⟨p, m⟩) fun w n => (u w n).trans k.2
    exact this g e

variable {r : MatRep F.G (Fin N) O} (h : r.IsRep O (pPlaces p))
include h

theorem rep_eq_of_toGQ_eq {a b : F.G} (e : toAbsoluteGalois p a = toAbsoluteGalois p b) : r a = r b := by
  have c : IsClosed (r.ker : Set F.G) := by
    convert isClosed_iInter fun i => isClosed_iInter fun k => ((h.2 i k).sub (.const ((1 : Matrix _ _ O) i k))).isClosed_mem ⊥
    ext; simp [sub_eq_zero, Matrix.ext_iff]
  exact r.eq_iff.2 <| (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 <| fixed_of_closed fx (H := r.ker.map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ c) (fun w n g m => ⟨⟨g, m.2⟩, h.unr _ ⟨w, n, m.1⟩, rfl⟩) _ (by simp [e])

theorem rep_ofAbsGaloisRat (g : F.G) : ∃ m : ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ F.G, r ⟨_, m⟩ = r g :=
  ⟨(F.G.mul_mem_cancel_left (inv_mem g.2)).1 (fx _ (by simp)), rep_eq_of_toGQ_eq fx h (by simp)⟩

end ArtinAllFields.EF.Sh
