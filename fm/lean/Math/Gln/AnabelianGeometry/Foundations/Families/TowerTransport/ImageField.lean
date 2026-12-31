import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.ValuationComap

noncomputable section

namespace PadicSections
namespace G
namespace TowerImageFieldTransport

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']

def imF (τL : L ≃+* L') (τA : A ≃+* A')
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x)) (E : IntermediateField L A) :
    IntermediateField L' A' :=
  (E.toSubfield.map (τA : A →+* A')).toIntermediateField (fun y =>
    (Subfield.mem_map).2 ⟨algebraMap L A (τL.symm y), E.algebraMap_mem _, by simp [hA]⟩)

theorem mem_imageField (τL : L ≃+* L') (τA : A ≃+* A')
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x)) (E : IntermediateField L A)
    (y : A') : y ∈ imF τL τA hA E ↔ τA.symm y ∈ E := by
  show y ∈ E.toSubfield.map (τA : A →+* A') ↔ _
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨τA.symm y, h, by simp⟩

theorem symm_alg (τL : L ≃+* L') (τA : A ≃+* A')
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x)) (y : L') :
    τA.symm (algebraMap L' A' y) = algebraMap L A (τL.symm y) := by
  apply τA.injective
  simp [hA]


variable (τL : L ≃+* L') (τA : A ≃+* A')
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x))

def eE (E : IntermediateField L A) : E ≃+* imF τL τA hA E where
  toFun x := ⟨τA x, (mem_imageField τL τA hA E _).2 (by simpa using x.2)⟩
  invFun y := ⟨τA.symm y, (mem_imageField τL τA hA E _).1 y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem coe_eE_apply (E : IntermediateField L A) (x : E) : ((eE τL τA hA E x : imF τL τA hA E) : A') = τA x :=
  rfl

theorem imageFieldEquiv_algebraMap (E : IntermediateField L A) (z : L) :
    eE τL τA hA E (algebraMap L E z) = algebraMap L' (imF τL τA hA E) (τL z) := by
  ext
  simp [coe_eE_apply, hA]

theorem eE_symm_algebraMap (E : IntermediateField L A) (z : L') :
    (eE τL τA hA E).symm (algebraMap L' (imF τL τA hA E) z) = algebraMap L E (τL.symm z) := by
  apply (eE τL τA hA E).injective
  rw [RingEquiv.apply_symm_apply, imageFieldEquiv_algebraMap, RingEquiv.apply_symm_apply]

theorem algebraMap_comp_eq_eE_comp (E : IntermediateField L A) :
    (algebraMap L' (imF τL τA hA E)).comp (τL : L →+* L') =
      ((eE τL τA hA E : E ≃+* imF τL τA hA E) : E →+* imF τL τA hA E).comp (algebraMap L E) := by
  ext z
  simp [imageFieldEquiv_algebraMap]

include hA in
theorem symm_algebraMap_compat : ∀ x, τA.symm (algebraMap L' A' x) = algebraMap L A (τL.symm x) :=
  symm_alg τL τA hA

theorem imageField_symm_imageField (E : IntermediateField L A) :
    imF τL.symm τA.symm (symm_algebraMap_compat τL τA hA) (imF τL τA hA E) = E := by
  ext x
  rw [mem_imageField, mem_imageField]
  simp

theorem imageField_imageField_symm (E : IntermediateField L' A') :
    imF τL τA hA (imF τL.symm τA.symm (symm_algebraMap_compat τL τA hA) E) = E := by
  ext x
  rw [mem_imageField, mem_imageField]
  simp

def imageFieldOrderIso : IntermediateField L A ≃o IntermediateField L' A' where
  toFun := imF τL τA hA
  invFun := imF τL.symm τA.symm (symm_algebraMap_compat τL τA hA)
  left_inv E := imageField_symm_imageField τL τA hA E
  right_inv E := imageField_imageField_symm τL τA hA E
  map_rel_iff' {E F} := by
    constructor
    · intro h x hx
      change imF τL τA hA E ≤ imF τL τA hA F at h
      have := h ((mem_imageField τL τA hA E (τA x)).2 (by simpa using hx))
      simpa [mem_imageField] using this
    · intro h y hy
      change y ∈ imF τL τA hA F
      change y ∈ imF τL τA hA E at hy
      rw [mem_imageField] at hy ⊢
      exact h hy

end TowerImageFieldTransport
end G
end PadicSections
