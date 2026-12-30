import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem comap_symm_valuation_le_iff (e : F ≃+* F') (V : ValuationSubring F) (x y : F) :
    (V.comap e.symm.toRingHom).valuation (e x) ≤ (V.comap e.symm.toRingHom).valuation (e y) ↔
      V.valuation x ≤ V.valuation y := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨e.symm a, a.2⟩, ?_⟩
    apply e.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    exact ha
  · rintro ⟨a, ha⟩
    refine ⟨⟨e a, by
      show e.symm.toRingHom (e a) ∈ V
      simp [a.2]⟩, ?_⟩
    simp only
    rw [← ha, map_mul]

theorem comap_symm_valuation_lt_iff (e : F ≃+* F') (V : ValuationSubring F) (x y : F) :
    (V.comap e.symm.toRingHom).valuation (e x) < (V.comap e.symm.toRingHom).valuation (e y) ↔
      V.valuation x < V.valuation y := by
  rw [← not_le, ← not_le, comap_symm_valuation_le_iff]

theorem comap_symm_valuation_eq_iff (e : F ≃+* F') (V : ValuationSubring F) (x y : F) :
    (V.comap e.symm.toRingHom).valuation (e x) = (V.comap e.symm.toRingHom).valuation (e y) ↔
      V.valuation x = V.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_symm_valuation_le_iff, comap_symm_valuation_le_iff]

theorem apply_mem_comap_symm_iff (e : F ≃+* F') (V : ValuationSubring F) (x : F) :
    e x ∈ V.comap e.symm.toRingHom ↔ x ∈ V := by
  show e.symm.toRingHom (e x) ∈ V ↔ x ∈ V
  simp

def PlaceMapAlgEquiv (e : F ≃ₐ[K] F') (V : HPlace K F) : HPlace K F' :=
  ⟨V.1.comap e.toRingEquiv.symm.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show e.symm (algebraMap K F' c) ∈ V.1
      rw [AlgEquiv.commutes]; exact V.2.1 c,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have : e.toRingEquiv y ∈ V.1.comap e.toRingEquiv.symm.toRingHom := h ▸ trivial
      exact (apply_mem_comap_symm_iff e.toRingEquiv V.1 y).1 this)⟩

theorem placeMapAlgEquiv_mem (e : F ≃ₐ[K] F') (V : HPlace K F) (x : F') :
    x ∈ (PlaceMapAlgEquiv e V).1 ↔ e.symm x ∈ V.1 := Iff.rfl

theorem placeMapAlgEquiv_mem' (e : F ≃ₐ[K] F') (V : HPlace K F) (x : F) :
    e x ∈ (PlaceMapAlgEquiv e V).1 ↔ x ∈ V.1 := by
  rw [placeMapAlgEquiv_mem]; simp

theorem placeMapAlgEquiv_symm (e : F ≃ₐ[K] F') (V : HPlace K F) :
    PlaceMapAlgEquiv e.symm (PlaceMapAlgEquiv e V) = V := by
  apply Subtype.ext
  ext x
  rw [placeMapAlgEquiv_mem, placeMapAlgEquiv_mem]
  simp

theorem placeMapAlgEquiv_apply_symm_apply (e : F ≃ₐ[K] F') (V : HPlace K F') :
    PlaceMapAlgEquiv e (PlaceMapAlgEquiv e.symm V) = V := by
  apply Subtype.ext
  ext x
  rw [placeMapAlgEquiv_mem, placeMapAlgEquiv_mem]
  simp

def PlaceCongr (e : F ≃ₐ[K] F') : HPlace K F ≃ HPlace K F' where
  toFun := PlaceMapAlgEquiv e
  invFun := PlaceMapAlgEquiv e.symm
  left_inv := placeMapAlgEquiv_symm e
  right_inv := placeMapAlgEquiv_apply_symm_apply e

theorem placeMap_valuation_le_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (x y : F) :
    (PlaceMapAlgEquiv e V).1.valuation (e x) ≤ (PlaceMapAlgEquiv e V).1.valuation (e y) ↔
      V.1.valuation x ≤ V.1.valuation y :=
  comap_symm_valuation_le_iff e.toRingEquiv V.1 x y

theorem placeMap_valuation_lt_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (x y : F) :
    (PlaceMapAlgEquiv e V).1.valuation (e x) < (PlaceMapAlgEquiv e V).1.valuation (e y) ↔
      V.1.valuation x < V.1.valuation y :=
  comap_symm_valuation_lt_iff e.toRingEquiv V.1 x y

theorem placeMap_valuation_lt_one_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (x : F) :
    (PlaceMapAlgEquiv e V).1.valuation (e x) < 1 ↔ V.1.valuation x < 1 := by
  have h := placeMap_valuation_lt_iff e V x 1
  rwa [map_one, map_one, map_one] at h

theorem placeMap_valuation_le_zpow_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (x t : F) (n : ℤ) :
    (PlaceMapAlgEquiv e V).1.valuation (e x) ≤ (PlaceMapAlgEquiv e V).1.valuation (e t) ^ n ↔
      V.1.valuation x ≤ V.1.valuation t ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀]
  exact placeMap_valuation_le_iff e V x (t ^ n)

theorem placeMap_valuation_eq_zpow_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (x t : F) (n : ℤ) :
    (PlaceMapAlgEquiv e V).1.valuation (e x) = (PlaceMapAlgEquiv e V).1.valuation (e t) ^ n ↔
      V.1.valuation x = V.1.valuation t ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀]
  exact comap_symm_valuation_eq_iff e.toRingEquiv V.1 x (t ^ n)

theorem isUnif_placeMapAlgEquiv_iff (e : F ≃ₐ[K] F') (V : HPlace K F) (t : F) :
    IsUnif (PlaceMapAlgEquiv e V) (e t) ↔ IsUnif V t := by
  unfold IsUnif
  rw [placeMap_valuation_lt_one_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    rw [← placeMap_valuation_le_iff e V]
    exact h2 _ ((placeMap_valuation_lt_one_iff e V a).2 ha)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    have ha' : (PlaceMapAlgEquiv e V).1.valuation (e (e.symm a)) < 1 := by simpa using ha
    have := (placeMap_valuation_le_iff e V (e.symm a) t).2 (h2 _ ((placeMap_valuation_lt_one_iff e V _).1 ha'))
    simpa using this

end G
end PadicSections
