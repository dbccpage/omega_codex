import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ClosedFieldIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ModelIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorInjectivity

noncomputable section

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

theorem base_equiv {k1 k1' F1 F1' : Type} [Field k1] [Field k1'] [Field F1] [Field F1']
    [Algebra k1 F1] [Algebra k1' F1'] (th1 : F1 ≃+* F1')
    (hr : Set.range (fun c : k1 => th1 (algebraMap k1 F1 c)) = Set.range (algebraMap k1' F1')) :
    ∃ e0 : k1 ≃+* k1', ∀ c, th1 (algebraMap k1 F1 c) = algebraMap k1' F1' (e0 c) := by
  have h : ∀ c : k1, ∃ c' : k1', algebraMap k1' F1' c' = th1 (algebraMap k1 F1 c) := fun c => by
    have : th1 (algebraMap k1 F1 c) ∈ Set.range (algebraMap k1' F1') := hr ▸ ⟨c, rfl⟩
    exact this
  choose f hf using h
  have inj' := (algebraMap k1' F1').injective
  let fr : k1 →+* k1' :=
    { toFun := f
      map_one' := inj' (by rw [hf, map_one, map_one, map_one])
      map_mul' := fun a b => inj' (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj' (by rw [hf, map_zero, map_zero, map_zero])
      map_add' := fun a b => inj' (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  have bij : Function.Bijective fr := by
    refine ⟨fun a b hab => ?_, fun c' => ?_⟩
    · have : th1 (algebraMap k1 F1 a) = th1 (algebraMap k1 F1 b) := by
        rw [← hf, ← hf]; exact congrArg _ hab
      exact (algebraMap k1 F1).injective (th1.injective this)
    · have : algebraMap k1' F1' c' ∈ Set.range (fun c : k1 => th1 (algebraMap k1 F1 c)) :=
        hr ▸ ⟨c', rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, inj' ((hf c).trans hc)⟩
  exact ⟨RingEquiv.ofBijective fr bij, fun c => (hf c).symm⟩

end ModelTensorInjectivity

namespace UltralimitFunctionField

theorem modelIsomorphismExtends_holds (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F] : C6 k1 KK F1 F := by
  intro k1' KK' F1' F' _ _ _ _ _ _ _ _ _ _ _ hM hM' hc hc' hu hcard th1 hr
  haveI := hc; haveI := hc'; haveI := hu
  haveI : IsAlgClosed KK := hM.2.1
  haveI : IsAlgClosed KK' := hM'.2.1
  obtain ⟨e0, he0⟩ := ModelTensorInjectivity.base_equiv th1 hr
  obtain ⟨ρ, hρ⟩ := ModelTensorInjectivity.exists_ringEquiv_extending_of_uncountable_of_mk_eq (k1 := k1) (k1' := k1') hcard e0
  obtain ⟨th, h1, h2⟩ := ModelTensorInjectivity.glue hM.2.2.2.2.1 hM'.2.2.2.2.1 (ModelTensorInjectivity.isLinearlyDisjointModel_of_model hM)
    (ModelTensorInjectivity.isLinearlyDisjointModel_of_model hM') e0 th1 ρ he0 hρ
  refine ⟨th, h1, ?_⟩
  have : (fun c : KK => th (algebraMap KK F c)) = algebraMap KK' F' ∘ ρ := funext h2
  rw [this, Set.range_comp, ρ.surjective.range_eq, Set.image_univ]

end UltralimitFunctionField
end G
end PadicSections
