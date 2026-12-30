import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.PlacesOfNormalSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.PlaceRepresentatives
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.PlaceRepresentatives

noncomputable section

namespace PadicSections
namespace G
namespace DatumCharacterDescent

variable {l : ℕ} (D : SdDatum l)

theorem t2Space_datumQuotientGroup : T2Space (DatumQuotientGroup D) := by
  have : TotallyDisconnectedSpace (DatumQuotientGroup D) := quotientTotallyDisconnected_holds l D
  rw [IsTopologicalGroup.t2Space_iff_one_closed]
  exact isClosed_singleton

variable (N : Subgroup (DatumQuotientGroup D))

def fNP : N.comap (QuotientGroup.mk' (sdJ D)) →* N :=
  ((QuotientGroup.mk' (sdJ D)).comp (N.comap (QuotientGroup.mk' (sdJ D))).subtype).codRestrict N
    (fun x => x.2)

theorem continuous_preimageProjection : Continuous (fNP D N) :=
  Continuous.subtype_mk (QuotientGroup.continuous_mk.comp continuous_subtype_val) _

theorem coe_preimageProjection_apply (x : N.comap (QuotientGroup.mk' (sdJ D))) :
    ((fNP D N x : N) : DatumQuotientGroup D) = QuotientGroup.mk' (sdJ D) (x : D.E) := rfl

theorem descend (hN : IsOpen (N : Set (DatumQuotientGroup D))) {M : Type} [CommGroup M]
    (ch : N.comap (QuotientGroup.mk' (sdJ D)) →* M)
    (hJ : ∀ x : N.comap (QuotientGroup.mk' (sdJ D)), (x : D.E) ∈ sdJ D → ch x = 1)
    (hker : IsOpen (ch.ker : Set (N.comap (QuotientGroup.mk' (sdJ D))))) :
    ∃ ψ : N →* M, IsOpen (ψ.ker : Set N) ∧ ∀ x : N.comap (QuotientGroup.mk' (sdJ D)),
      ψ (fNP D N x) = ch x := by
  have hsurj : Function.Surjective (fNP D N) := by
    intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (sdJ D) (y : DatumQuotientGroup D)
    exact ⟨⟨x, by show (QuotientGroup.mk' (sdJ D)) x ∈ N; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
  have hwd : ∀ x x', fNP D N x = fNP D N x' → ch x = ch x' := by
    intro x x' h
    have h1 : (QuotientGroup.mk' (sdJ D)) (x : D.E) = (QuotientGroup.mk' (sdJ D)) (x' : D.E) := congrArg Subtype.val h
    have h2 : ((x⁻¹ * x' : N.comap (QuotientGroup.mk' (sdJ D))) : D.E) ∈ sdJ D := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← QuotientGroup.eq]; exact h1
    have := hJ _ h2
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  choose s hs using hsurj
  let ψ : N →* M :=
    { toFun := fun y => ch (s y)
      map_one' := by rw [hwd (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun y y' => by
        rw [← map_mul]; exact hwd _ _ (by rw [map_mul, hs, hs, hs]) }
  have hspec : ∀ x, ψ (fNP D N x) = ch x := fun x => hwd _ _ (hs _)
  refine ⟨ψ, ?_, hspec⟩
  have hopen : IsOpenMap (fun x : N.comap (QuotientGroup.mk' (sdJ D)) => (fNP D N x : N)) := by
    intro U hU
    have hNPo : IsOpen ((N.comap (QuotientGroup.mk' (sdJ D)) : Subgroup D.E) : Set D.E) := hN.preimage QuotientGroup.continuous_mk
    have hU' : IsOpen (Subtype.val '' U : Set D.E) := hNPo.isOpenMap_subtype_val _ hU
    have hV : IsOpen ((QuotientGroup.mk' (sdJ D)) '' (Subtype.val '' U)) := QuotientGroup.isOpenMap_coe _ hU'
    have : (fun x : N.comap (QuotientGroup.mk' (sdJ D)) => (fNP D N x : N)) '' U = Subtype.val ⁻¹' ((QuotientGroup.mk' (sdJ D)) '' (Subtype.val '' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, hx, Subtype.ext hy⟩
    rw [this]; exact hV.preimage continuous_subtype_val
  have : (ψ.ker : Set N) = (fun x : N.comap (QuotientGroup.mk' (sdJ D)) => (fNP D N x : N)) '' (ch.ker : Set _) := by
    ext y
    constructor
    · intro hy
      refine ⟨s y, ?_, hs y⟩
      show ch (s y) = 1
      exact hy
    · rintro ⟨x, hx, rfl⟩
      show ψ (fNP D N x) = 1
      rw [hspec]; exact hx
  rw [this]; exact hopen _ hker

end DatumCharacterDescent
end G
end PadicSections

end
