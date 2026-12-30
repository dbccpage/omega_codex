import Gln.ForMathlib.Probability.Independent

theorem Discrete.Uniform.blocks {B α : Type} {E : SampleSpace → B ⊕ B → α} (hE : Uniform E) :
    Uniform (tuple fun β => pair (E · (.inl β)) (E · (.inr β))) :=
  hE.comp (.of_bijective ((Equiv.sumArrowEquivProdArrow ..).trans
    (Equiv.arrowProdEquivProdArrow B (fun _ => α) fun _ => α).symm).bijective)

namespace DigitHeight

@[simps apply] def shear {R B : Type*} [CommRing R] (c : B → R) : (B ⊕ B → R) ≃ₗ[R] B ⊕ B → R where
  toFun v := Sum.elim (v ∘ .inl + c * v ∘ .inr) (v ∘ .inr)
  invFun v := Sum.elim (v ∘ .inl - c * v ∘ .inr) (v ∘ .inr)
  map_add' _ _ := by simp [funext_iff, mul_add, add_add_add_comm]
  map_smul' _ _ := by simp [funext_iff, mul_add, mul_left_comm]
  left_inv _ := by simp
  right_inv _ := by simp

end DigitHeight
