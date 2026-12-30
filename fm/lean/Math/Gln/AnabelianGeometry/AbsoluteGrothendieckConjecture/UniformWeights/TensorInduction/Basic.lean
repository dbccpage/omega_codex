import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.CharacterCocycle

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section

abbrev primeTensorPower (p : ℕ) [Fact p.Prime] (B : Type) [AddCommGroup B] [Module (ZMod p) B] : Type :=
  PiTensorProduct (ZMod p) (fun _ : ZMod p => B)

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)
variable {B : Type} [AddCommGroup B] [Module (ZMod p) B] (r : Representation (ZMod p) U B)

def tensorInductionOperator (g : G) : primeTensorPower p B →ₗ[ZMod p] primeTensorPower p B :=
  (reindex (ZMod p) (fun _ : ZMod p => B) (Equiv.addRight (F.χ g))).toLinearMap ∘ₗ
    map (fun q => r (sectionCocycle F g q))

theorem op_tprod (g : G) (b : ZMod p → B) :
    tensorInductionOperator F r g (tprod (ZMod p) b) =
      tprod (ZMod p) (fun q => r (sectionCocycle F g (q - F.χ g)) (b (q - F.χ g))) := by
  simp only [tensorInductionOperator, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_tprod,
    reindex_tprod]
  have hs : ∀ i, (Equiv.addRight (F.χ g)).symm i = i - F.χ g := fun i =>
    Equiv.symm_apply_eq _ |>.2 (by simp)
  simp only [hs]

theorem tensorInductionOperator_one : tensorInductionOperator F r 1 = 1 := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
  simp only [LinearMap.compMultilinearMap_apply, op_tprod, sectionCocycle_one,
    map_one, Module.End.one_apply]
  rw [cyclicCharacter_one]
  congr 1; funext q; rw [sub_zero]

theorem tensorInductionOperator_mul (g h : G) : tensorInductionOperator F r (g * h) = tensorInductionOperator F r g * tensorInductionOperator F r h := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, op_tprod]
  congr 1; funext q
  have e1 : q - F.χ (g * h) + F.χ h = q - F.χ g := by rw [F.hmul]; ring
  have e2 : q - F.χ (g * h) = q - F.χ g - F.χ h := by rw [F.hmul]; ring
  rw [sectionCocycle_mul₂, e1, map_mul, Module.End.mul_apply, e2]

def tensorInducedRep : Representation (ZMod p) G (primeTensorPower p B) where
  toFun := tensorInductionOperator F r
  map_one' := tensorInductionOperator_one F r
  map_mul' := tensorInductionOperator_mul F r

theorem tensorInduction_apply (g : G) : tensorInducedRep F r g = tensorInductionOperator F r g := rfl

theorem map_comp_tensorInduction {A : Type} [AddCommGroup A] [Module (ZMod p) A] (rA : Representation (ZMod p) U A)
    (f : A →ₗ[ZMod p] B) (hf : ∀ (u : U) (a : A), f (rA u a) = r u (f a)) (g : G) :
    map (fun _ : ZMod p => f) ∘ₗ tensorInducedRep F rA g = tensorInducedRep F r g ∘ₗ map (fun _ : ZMod p => f) := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, tensorInduction_apply, op_tprod,
    map_tprod, hf]

theorem map_tensorInduction_apply {A : Type} [AddCommGroup A] [Module (ZMod p) A] (rA : Representation (ZMod p) U A)
    (f : A →ₗ[ZMod p] B) (hf : ∀ (u : U) (a : A), f (rA u a) = r u (f a)) (g : G) (m : primeTensorPower p A) :
    map (fun _ : ZMod p => f) (tensorInducedRep F rA g m) = tensorInducedRep F r g (map (fun _ : ZMod p => f) m) :=
  LinearMap.congr_fun (map_comp_tensorInduction F r rA f hf g) m

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
