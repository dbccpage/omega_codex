import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplementaryBlockProjection
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det

variable {n : ℕ} {R R' G : Type} [CommRing R] [CommRing R'] [Group G]

def algOf (x : G → El n R) (g : G) : MatrixVectorAlgebra n R := MatrixVectorAlgebra.mk (x g).y fun j => (x g).e j * tail j (x g⁻¹).y

theorem algOf_one (x : G → El n R) (h1 : x 1 = 1) : algOf x 1 = 1 := by
  ext1 <;> simp [algOf, h1]

section
variable (x : G → El n R) (h1 : x 1 = 1) (hm : ∀ g h, x (g * h) = groupLaw₂ 0 (x g) (x h))
include h1 hm

theorem tail_inv_of (j : Fin n) (g : G) : tail j (x g⁻¹).y * tail j (x g).y = 1 := by
  rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← hm, inv_mul_cancel, h1]; simp

theorem toElement_algebraOf (g : G) : toEl (algOf x g) = x g := by
  ext <;> simp [algOf, mul_assoc, tail_inv_of x h1 hm]

theorem algOf_mul (g g' : G) : algOf x (g * g') = algOf x g * algOf x g' := .symm <|
  eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (tail_inv_of x h1 hm j _)) (by simp only [toEl_mul_eq_gmul, toElement_algebraOf x h1 hm, hm])
end

theorem hom_map (x : G → El n R) (f : R →+* R') (h1 : x 1 = 1) (hm : ∀ g h, x (g * h) = groupLaw₂ 0 (x g) (x h)) :
    (fun g => (x g).map f) 1 = 1 ∧ ∀ g h, (fun g => (x g).map f) (g * h) = groupLaw₂ 0 ((x g).map f) ((x h).map f) := by
  refine ⟨by simp only [h1, El.map_one], fun g h => ?_⟩
  simp only [hm, map_groupMul]
  congr 1
  funext j
  simp

end ArtinAllFieldsProofs.ComplementaryBlockProjection
