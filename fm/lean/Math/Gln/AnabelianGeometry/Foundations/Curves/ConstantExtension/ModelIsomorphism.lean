import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorMap

noncomputable section

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

open scoped TensorProduct

def modelTensorMap (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F] : F1 ⊗[k1] KK →ₐ[k1] F :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k1 F1 F) (IsScalarTower.toAlgHom k1 KK F)
    (fun _ _ => Commute.all _ _)

def IsLinearlyDisjointModel (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F] : Prop :=
  Function.Injective (modelTensorMap k1 KK F1 F)

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F]

theorem modelTensorMap_tmul (a : F1) (c : KK) :
    modelTensorMap k1 KK F1 F (a ⊗ₜ c) = algebraMap F1 F a * algebraMap KK F c := by
  simp [modelTensorMap, Algebra.TensorProduct.lift_tmul]

theorem modelTensorMap_surj (htop : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤)
    (z : F) : ∃ x y : F1 ⊗[k1] KK, z = modelTensorMap k1 KK F1 F x / modelTensorMap k1 KK F1 F y := by
  let T : Subalgebra KK F :=
    { toSubsemiring := (modelTensorMap k1 KK F1 F).range.toSubsemiring
      algebraMap_mem' := fun c => ⟨(1 : F1) ⊗ₜ c, by simp [modelTensorMap_tmul]⟩ }
  have hle : Algebra.adjoin KK (Set.range (algebraMap F1 F)) ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    exact ⟨a ⊗ₜ (1 : KK), by simp [modelTensorMap_tmul]⟩
  have hz : z ∈ IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) := by
    rw [htop]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  obtain ⟨x, hx⟩ := hle hr
  obtain ⟨y, hy⟩ := hle hs
  exact ⟨x, y, by rw [← hx, ← hy]; rfl⟩

end ModelTensorInjectivity
end G
end PadicSections

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

open scoped TensorProduct

theorem glue {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F]
    {k1' KK' F1' F' : Type} [Field k1'] [Field KK'] [Field F1'] [Field F'] [Algebra k1' KK']
    [Algebra k1' F1'] [Algebra KK' F'] [Algebra F1' F'] [Algebra k1' F'] [IsScalarTower k1' KK' F']
    [IsScalarTower k1' F1' F']
    (htop : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤)
    (htop' : IntermediateField.adjoin KK' (Set.range (algebraMap F1' F')) = ⊤)
    (hD : IsLinearlyDisjointModel k1 KK F1 F) (hD' : IsLinearlyDisjointModel k1' KK' F1' F') (e0 : k1 ≃+* k1') (th1 : F1 ≃+* F1')
    (ρ : KK ≃+* KK') (h1 : ∀ c, th1 (algebraMap k1 F1 c) = algebraMap k1' F1' (e0 c))
    (h2 : ∀ c, ρ (algebraMap k1 KK c) = algebraMap k1' KK' (e0 c)) :
    ∃ th : F ≃+* F', (∀ a, th (algebraMap F1 F a) = algebraMap F1' F' (th1 a)) ∧
      ∀ c, th (algebraMap KK F c) = algebraMap KK' F' (ρ c) := by
  have h1' : ∀ c, th1.symm (algebraMap k1' F1' c) = algebraMap k1 F1 (e0.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, h1, RingEquiv.apply_symm_apply]
  have h2' : ∀ c, ρ.symm (algebraMap k1' KK' c) = algebraMap k1 KK (e0.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, h2, RingEquiv.apply_symm_apply]
  let u := tensorMapOfCompatibleEquivs e0 th1 ρ h1 h2
  let v := tensorMapOfCompatibleEquivs e0.symm th1.symm ρ.symm h1' h2'
  have hvu : ∀ x, v (u x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [u, v, tensorMapOfCompatibleEquivs_tmul, RingEquiv.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have huv : ∀ x, u (v x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [u, v, tensorMapOfCompatibleEquivs_tmul, RingEquiv.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let E : F1 ⊗[k1] KK ≃+* F1' ⊗[k1'] KK' :=
    { toFun := u, invFun := v, left_inv := hvu, right_inv := huv, map_mul' := u.map_mul,
      map_add' := u.map_add }
  letI : Algebra (F1 ⊗[k1] KK) F := (modelTensorMap k1 KK F1 F).toRingHom.toAlgebra
  letI : Algebra (F1' ⊗[k1'] KK') F' := (modelTensorMap k1' KK' F1' F').toRingHom.toAlgebra
  have hA : ∀ x, algebraMap (F1 ⊗[k1] KK) F x = modelTensorMap k1 KK F1 F x := fun _ => rfl
  have hA' : ∀ x, algebraMap (F1' ⊗[k1'] KK') F' x = modelTensorMap k1' KK' F1' F' x := fun _ => rfl
  haveI : FaithfulSMul (F1 ⊗[k1] KK) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hD
  haveI : FaithfulSMul (F1' ⊗[k1'] KK') F' := (faithfulSMul_iff_algebraMap_injective _ _).2 hD'
  haveI : IsFractionRing (F1 ⊗[k1] KK) F := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨x, y, h⟩ := modelTensorMap_surj (k1 := k1) htop z
    exact ⟨x, y, by rw [hA, hA, h]⟩)
  haveI : IsFractionRing (F1' ⊗[k1'] KK') F' := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨x, y, h⟩ := modelTensorMap_surj (k1 := k1') htop' z
    exact ⟨x, y, by rw [hA', hA', h]⟩)
  refine ⟨IsFractionRing.ringEquivOfRingEquiv E, fun a => ?_, fun c => ?_⟩
  · have : algebraMap F1 F a = algebraMap (F1 ⊗[k1] KK) F (a ⊗ₜ 1) := by
      rw [hA, modelTensorMap_tmul, map_one, mul_one]
    rw [this, IsFractionRing.ringEquivOfRingEquiv_algebraMap, hA']
    show modelTensorMap k1' KK' F1' F' (u (a ⊗ₜ 1)) = _
    rw [tensorMapOfCompatibleEquivs_tmul, modelTensorMap_tmul, map_one, map_one, mul_one]
  · have : algebraMap KK F c = algebraMap (F1 ⊗[k1] KK) F (1 ⊗ₜ c) := by
      rw [hA, modelTensorMap_tmul, map_one, one_mul]
    rw [this, IsFractionRing.ringEquivOfRingEquiv_algebraMap, hA']
    show modelTensorMap k1' KK' F1' F' (u (1 ⊗ₜ c)) = _
    rw [tensorMapOfCompatibleEquivs_tmul, modelTensorMap_tmul, map_one, map_one, one_mul]

end ModelTensorInjectivity
end G
end PadicSections
