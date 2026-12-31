import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusFiniteness

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

def iS {p : ℕ} {K : Type} [Field K] (σ : HE.GK K) : LL p K ≃+* LL p K where
  toFun y := ⟨σ y, constantExtensionGaloisStable_holds p K σ y y.2⟩
  invFun y := ⟨σ.symm y, constantExtensionGaloisStable_holds p K σ.symm y y.2⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply _)
  right_inv y := Subtype.ext (σ.apply_symm_apply _)
  map_mul' y z := Subtype.ext (map_mul σ _ _)
  map_add' y z := Subtype.ext (map_add σ _ _)

def IsGeometricPlaceOver (p : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K))
    (V0 : ValuationSubring (LL p K)) : Prop :=
  (∀ c : kk p K, algebraMap (kk p K) (LL p K) c ∈ V0) ∧ V0 ≠ ⊤ ∧
    V0.comap (algebraMap K (LL p K)) ∈ S

theorem over_iff {p : ℕ} {K : Type} [Field K] {S : Set (ValuationSubring K)} (E : Type) [Field E]
    [Algebra (LL p K) E] (W : ValuationSubring E) :
    twOverSet (kk p K) (LL p K) (SL p K S) E W ↔ IsGeometricPlaceOver p K S (W.comap (algebraMap (LL p K) E)) := by
  constructor
  · rintro ⟨V, hV, h⟩
    rw [h]
    exact ⟨V.2.1, V.2.2, hV⟩
  · intro h
    exact ⟨⟨_, h.1, h.2.1⟩, h.2.2, rfl⟩

theorem Pp_comap_iS {p : ℕ} {K : Type} [Field K] {S : Set (ValuationSubring K)} (σ : HE.GK K)
    (V0 : ValuationSubring (LL p K)) (h : IsGeometricPlaceOver p K S V0) :
    IsGeometricPlaceOver p K S (V0.comap (iS (p := p) σ).toRingHom) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c => ?_, fun h => h2 ?_, ?_⟩
  · show iS σ (algebraMap (kk p K) (LL p K) c) ∈ V0
    have e : iS σ (algebraMap (kk p K) (LL p K) c) =
        algebraMap (kk p K) (LL p K) ⟨σ c, constantsGaloisStable₂_holds p K σ c c.2⟩ := Subtype.ext rfl
    rw [e]
    exact h1 _
  · refine eq_top_iff.2 fun y _ => ?_
    have hy : (iS (p := p) σ).symm y ∈ V0.comap (iS (p := p) σ).toRingHom := by
      rw [h]; trivial
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy
  · have hc : (iS (p := p) σ).toRingHom.comp (algebraMap K (LL p K)) = algebraMap K (LL p K) :=
      RingHom.ext fun r => Subtype.ext (σ.commutes r)
    rw [ValuationSubring.comap_comap, hc]
    exact h3

theorem comap_back {p : ℕ} {K : Type} [Field K] (σ : HE.GK K) (V0 : ValuationSubring (LL p K)) :
    (V0.comap (iS (p := p) σ).toRingHom).comap (iS (p := p) σ.symm).toRingHom = V0 := by
  ext y
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show (iS σ) ((iS σ.symm) y) ∈ V0 ↔ y ∈ V0
  rw [show (iS (p := p) σ) ((iS σ.symm) y) = y from Subtype.ext (σ.apply_symm_apply _)]

theorem isGeometricPlaceOver_iff_comap {p : ℕ} {K : Type} [Field K] {S : Set (ValuationSubring K)} (σ : HE.GK K)
    (V0 : ValuationSubring (LL p K)) :
    IsGeometricPlaceOver p K S V0 ↔ IsGeometricPlaceOver p K S (V0.comap (iS (p := p) σ).toRingHom) := by
  refine ⟨Pp_comap_iS σ V0, fun h => ?_⟩
  have := Pp_comap_iS σ.symm _ h
  rwa [comap_back] at this

theorem geometricTower_placesOver_holds : OvP := by
  intro p K _ l S σ ph hph W
  rw [over_iff, over_iff]
  have e : (W.comap ph.toRingHom).comap (algebraMap (LL p K) (TT p K l S)) =
      (W.comap (algebraMap (LL p K) (TT p K l S))).comap (iS (p := p) σ).toRingHom := by
    rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]
    congr 1
    exact RingHom.ext fun y => Subtype.ext (hph _)
  rw [e]
  exact isGeometricPlaceOver_iff_comap σ _

end FrobeniusTowerRestriction
end G
end PadicSections
