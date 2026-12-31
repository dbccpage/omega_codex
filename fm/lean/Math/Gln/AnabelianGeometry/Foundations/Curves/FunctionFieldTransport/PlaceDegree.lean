import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.Place

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

def PlaceRingLinearEquiv (e : F ≃ₐ[K] F') (V : HPlace K F) :
    V.ring ≃ₗ[K] (PlaceMapAlgEquiv e V).ring where
  toFun x := ⟨e x, (placeMapAlgEquiv_mem' e V x).2 x.2⟩
  invFun y := ⟨e.symm y, ((placeMapAlgEquiv_mem e V y).1 y.2)⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv x := by ext; simp
  right_inv y := by ext; simp

theorem placeMapAlgEquiv_deg (e : F ≃ₐ[K] F') (V : HPlace K F) :
    (PlaceMapAlgEquiv e V).deg = V.deg := by
  unfold HPlace.deg
  symm
  refine LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ (PlaceRingLinearEquiv e V) ?_)
  ext y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.mem_comap]
  show V.1.valuation (e.symm y) < 1 ↔ (PlaceMapAlgEquiv e V).1.valuation (y : F') < 1
  rw [← placeMap_valuation_lt_one_iff e V]
  simp

end G
end PadicSections
