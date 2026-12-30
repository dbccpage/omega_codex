import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Kernel
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KernelElementDescent
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres TensorProduct ArtinAllFieldsProofs.BasePointObstruction ArtinAllFieldsProofs.LiftOfKilledObstruction

variable {n : ℕ} {C : Type} [CommRing C] (N : Ideal C)

theorem sub_mem_of_map_quotient_eq {g g' : El n C} (h : g.map (Ideal.Quotient.mk N) = g'.map (Ideal.Quotient.mk N)) :
    g - g' ∈ el N := by
  have := (sub_ker (Ideal.Quotient.mk N)).2 h
  rwa [Ideal.mk_ker] at this

variable {R₀ : Type} [CommRing R₀] [Module R₀ N]

theorem map_one_add (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : (1 + ιN N m).map (Ideal.Quotient.mk N) = 1 := by
  have h0 : (ιN N m).map (Ideal.Quotient.mk N) = 0 :=
    (mem_el_ker_iff_map_eq_zero (Ideal.Quotient.mk N)).1 (by rw [Ideal.mk_ker]; exact ιN_mem N m)
  rw [matrixVectorPair_map_add, El.map_one, h0, add_zero]

theorem gmul_one_add_sub_mem_el (t : Fin n → C) (g : El n C) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : groupLaw₂ t g (1 + ιN N m) - g ∈ el N :=
  sub_mem_of_map_quotient_eq N (by rw [map_groupMul, map_one_add, groupMul_one])

theorem one_add_gmul_sub_mem_el (t : Fin n → C) (g : El n C) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : groupLaw₂ t (1 + ιN N m) g - g ∈ el N :=
  sub_mem_of_map_quotient_eq N (by rw [map_groupMul, map_one_add, one_groupMul])

variable {p : ℕ} [Fact p.Prime] {D : ArtinAllFields.EF.Setting p}

theorem rep_inv (X : D.K.G →* MatrixVectorAlgebra n R₀) (a : D.K.G) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) : obstructionRep X N a (obstructionRep X N a⁻¹ m) = m := by
  show (obstructionRep X N a * obstructionRep X N a⁻¹) m = m
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem obstructionRep_rTensor (X : D.K.G →* MatrixVectorAlgebra n R₀) (a : D.K.G) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    (LinearMap.mulRight R₀ (X a)).rTensor N (obstructionRep X N a m) = (LinearMap.mulLeft R₀ (X a)).rTensor N m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul z w =>
    simp only [obstructionRep, adX, Representation.tprod_apply, MonoidHom.coe_mk, OneHom.coe_mk, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, LinearMap.mulLeftRight_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      Representation.trivial_apply, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hN : N * N = ⊥) (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0)
include hN ht

theorem move (X : D.K.G →* MatrixVectorAlgebra n R₀) (x : El n C) (a : D.K.G) (hres : Resid N x (X a))
    (hunit : ∀ j, IsUnit (tail j x.y)) (hXu : ∀ j, IsUnit (tail j (X a).y)) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N) :
    groupLaw₂ t (1 + ιN N (obstructionRep X N a m)) x = groupLaw₂ t x (1 + ιN N m) :=
  one_add_gmul_eq_gmul_one_add N hN t ht x (X a) hres hunit hXu _ _ (obstructionRep_rTensor N X a m).symm

theorem cancel (X : D.K.G →* MatrixVectorAlgebra n R₀) (x : El n C) (a : D.K.G) (hres : Resid N x (X a))
    (hunit : ∀ j, IsUnit (tail j x.y)) (hXu : ∀ j, IsUnit (tail j (X a).y)) {A B : MatrixVectorAlgebra n R₀ ⊗[R₀] N}
    (h : groupLaw₂ t (1 + ιN N A) x = groupLaw₂ t (1 + ιN N B) x) : A = B := by
  have hA := move N hN t ht X x a hres hunit hXu (obstructionRep X N a⁻¹ A)
  have hB := move N hN t ht X x a hres hunit hXu (obstructionRep X N a⁻¹ B)
  rw [rep_inv] at hA hB
  obtain ⟨m, -, hm⟩ := existsUnique_eq_gmul_one_add N hN t ht x (X a) hres hunit ((Group.isUnit a).map X)
    (groupLaw₂ t x (1 + ιN N (obstructionRep X N a⁻¹ A))) (gmul_one_add_sub_mem_el N t x _)
  have e1 := hm _ rfl
  have e2 := hm (obstructionRep X N a⁻¹ B) (by rw [← hA, h, hB])
  rw [← rep_inv N X a A, ← rep_inv N X a B, e1, e2]

end ArtinAllFieldsProofs.KernelElementDescent
