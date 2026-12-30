import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Frobenius

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

section

variable {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K] (f : Finset (B.HPlace ka K))
  {L' : IntermediateField K (HE.Cl K)} [Algebra (kk p K) L']

def StableFieldRestrictAut (hL : ∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') (σ : HE.GK K) : L' ≃+* L' where
  toFun y := ⟨σ y, hL σ y⟩
  invFun y := ⟨σ.symm y, by simpa using hL σ⁻¹ y⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply _)
  right_inv y := Subtype.ext (σ.apply_symm_apply _)
  map_mul' y z := Subtype.ext (map_mul σ _ _)
  map_add' y z := Subtype.ext (map_add σ _ _)

def IsPlaceOverFinsetOfPlaces (V0 : ValuationSubring L') : Prop :=
  (∀ c : kk p K, algebraMap (kk p K) L' c ∈ V0) ∧ V0 ≠ ⊤ ∧
    ∃ y ∈ f, V0.comap (algebraMap K L') = y.1

theorem overSet_placesOverConductor_iff (E : Type) [Field E] [Algebra L' E] (W : ValuationSubring E) :
    twOverSet (kk p K) L' (PlacesOverFinsetOfPlaces (p := p) f L') E W ↔
      IsPlaceOverFinsetOfPlaces (p := p) f (W.comap (algebraMap L' E)) := by
  constructor
  · rintro ⟨V, hV, h⟩
    rw [h]
    exact ⟨V.2.1, V.2.2, hV⟩
  · intro h
    exact ⟨⟨_, h.1, h.2.1⟩, h.2.2, rfl⟩

theorem isPlaceOverFinsetOfPlaces_comap (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hL : ∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') (σ : HE.GK K)
    (V0 : ValuationSubring L') (h : IsPlaceOverFinsetOfPlaces (p := p) f V0) :
    IsPlaceOverFinsetOfPlaces (p := p) f (V0.comap (StableFieldRestrictAut hL σ).toRingHom) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c => ?_, fun h => h2 ?_, ?_⟩
  · show StableFieldRestrictAut hL σ (algebraMap (kk p K) L' c) ∈ V0
    have e : StableFieldRestrictAut hL σ (algebraMap (kk p K) L' c) =
        algebraMap (kk p K) L' ⟨σ c, FrobeniusTowerRestriction.constantsGaloisStable₂_holds p K σ c c.2⟩ := by
      apply Subtype.ext
      show σ ((algebraMap (kk p K) L' c : L') : HE.Cl K) = _
      rw [hc, hc]
    rw [e]
    exact h1 _
  · refine eq_top_iff.2 fun y _ => ?_
    have hy : (StableFieldRestrictAut hL σ).symm y ∈ V0.comap (StableFieldRestrictAut hL σ).toRingHom := by
      rw [h]; trivial
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy
  · have hcK : (StableFieldRestrictAut hL σ).toRingHom.comp (algebraMap K L') = algebraMap K L' :=
      RingHom.ext fun r => Subtype.ext (σ.commutes r)
    rw [ValuationSubring.comap_comap, hcK]
    exact h3

theorem comap_comap_stableFieldRestrictAut_symm (hL : ∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') (σ : HE.GK K)
    (V0 : ValuationSubring L') :
    (V0.comap (StableFieldRestrictAut hL σ).toRingHom).comap (StableFieldRestrictAut hL σ.symm).toRingHom = V0 := by
  ext y
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (StableFieldRestrictAut hL σ) ((StableFieldRestrictAut hL σ.symm) y) ∈ V0 ↔ y ∈ V0
  rw [show (StableFieldRestrictAut hL σ) ((StableFieldRestrictAut hL σ.symm) y) = y from Subtype.ext (σ.apply_symm_apply _)]

theorem isPlaceOverFinsetOfPlaces_iff (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hL : ∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') (σ : HE.GK K)
    (V0 : ValuationSubring L') :
    IsPlaceOverFinsetOfPlaces (p := p) f V0 ↔ IsPlaceOverFinsetOfPlaces (p := p) f (V0.comap (StableFieldRestrictAut hL σ).toRingHom) := by
  refine ⟨isPlaceOverFinsetOfPlaces_comap f hc hL σ V0, fun h => ?_⟩
  have := isPlaceOverFinsetOfPlaces_comap f hc hL σ.symm _ h
  rwa [comap_comap_stableFieldRestrictAut_symm] at this

end

end G
end PadicSections
