import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B

theorem functionDegree_algebraMap_eq_finrank_mul {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (x : F) :
    FunctionFieldElementDegree k E (algebraMap F E x) = Module.finrank F E * FunctionFieldElementDegree k F x := by
  unfold FunctionFieldElementDegree
  let K0 := IntermediateField.adjoin k ({x} : Set F)
  let φ : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  have hE' : IntermediateField.adjoin k ({algebraMap F E x} : Set E) = K0.map φ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  have h1 : Module.finrank K0 E = Module.finrank (K0.map φ) E :=
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 φ).toRingEquiv
      (RingEquiv.refl E) (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank K0 F E, mul_comm]

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def DivisorPosPart₂ (D : HDiv k F) : HDiv k F :=
  D.mapRange (fun n => max 0 n) (by simp)

noncomputable def DivisorNegPart (D : HDiv k F) : HDiv k F :=
  D.mapRange (fun n => max 0 (-n)) (by simp)

theorem divisorPosPart₂_apply (D : HDiv k F) (V : HPlace k F) : DivisorPosPart₂ D V = max 0 (D V) :=
  Finsupp.mapRange_apply ..

theorem divisorNegPart_apply (D : HDiv k F) (V : HPlace k F) : DivisorNegPart D V = max 0 (-D V) :=
  Finsupp.mapRange_apply ..

theorem eq_divisorPosPart_sub_divisorNegPart (D : HDiv k F) : D = DivisorPosPart₂ D - DivisorNegPart D := by
  ext V
  rw [Finsupp.sub_apply, divisorPosPart₂_apply, divisorNegPart_apply]
  omega

theorem divisorPosPart₂_nonneg (D : HDiv k F) : 0 ≤ DivisorPosPart₂ D := fun V => by
  rw [divisorPosPart₂_apply]; simp

theorem divisorNegPart_nonneg (D : HDiv k F) : 0 ≤ DivisorNegPart D := fun V => by
  rw [divisorNegPart_apply]; simp

theorem divisorPosPart_eq_zero_or_divisorNegPart_eq_zero (D : HDiv k F) (V : HPlace k F) :
    DivisorPosPart₂ D V = 0 ∨ DivisorNegPart D V = 0 := by
  rw [divisorPosPart₂_apply, divisorNegPart_apply]; omega

theorem deg_eq_sum_support_of_deg_one₂ (hd : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    D.deg = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp [hd]

end

end G
end PadicSections
