import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

section Push

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem pairing_divisor_push_push_eq_mapDomain_comp (s t : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s (HDiv.push t D) = Finsupp.mapDomain (HPlace.push s ∘ HPlace.push t) D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.mapDomain_comp]

theorem pairing_divisor_push_push_inv₂ (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s (HDiv.push s.inv D) = D := by
  rw [pairing_divisor_push_push_eq_mapDomain_comp]
  have h : (HPlace.push s ∘ HPlace.push s.inv) = id := funext fun V => HPlace.push_inv s V
  rw [h, Finsupp.mapDomain_id]

theorem pairing_divisor_push_inv_push (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s.inv (HDiv.push s D) = D := by
  rw [pairing_divisor_push_push_eq_mapDomain_comp]
  have h : (HPlace.push s.inv ∘ HPlace.push s) = id := funext fun V => HPlace.inv_push s V
  rw [h, Finsupp.mapDomain_id]

theorem pairing_functionFieldAut_symm_comm_of_comm (s t : ConstantPreservingAut₃ k F) (h : ∀ x, s.σ (t.σ x) = t.σ (s.σ x)) (x : F) :
    t.σ.symm (s.σ.symm x) = s.σ.symm (t.σ.symm x) := by
  apply t.σ.injective
  rw [RingEquiv.apply_symm_apply]
  apply s.σ.injective
  rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem pairing_hplace_comm (s t : ConstantPreservingAut₃ k F) (h : ∀ x, s.σ (t.σ x) = t.σ (s.σ x))
    (V : HPlace k F) : HPlace.push s (HPlace.push t V) = HPlace.push t (HPlace.push s V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change t.σ.symm (s.σ.symm x) ∈ V.1 ↔ s.σ.symm (t.σ.symm x) ∈ V.1
  rw [pairing_functionFieldAut_symm_comm_of_comm s t h x]

theorem pairing_divisor_push_comm (s t : ConstantPreservingAut₃ k F) (h : ∀ x, s.σ (t.σ x) = t.σ (s.σ x))
    (D : HDiv k F) : HDiv.push s (HDiv.push t D) = HDiv.push t (HDiv.push s D) := by
  rw [pairing_divisor_push_push_eq_mapDomain_comp, pairing_divisor_push_push_eq_mapDomain_comp]
  have e : (HPlace.push s ∘ HPlace.push t) = (HPlace.push t ∘ HPlace.push s) :=
    funext fun V => pairing_hplace_comm s t h V
  rw [e]

theorem pairing_pic0_inv (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (x : PicardZero k F) :
    PicardZero.push hd s (PicardZero.push hd s.inv x) = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (DegreeZeroDivisors.push hd s (DegreeZeroDivisors.push hd s.inv D)) : PicardZero k F) = _
  congr 1
  apply Subtype.ext
  exact pairing_divisor_push_push_inv₂ s D.1

theorem pairing_pic0_inv' (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (x : PicardZero k F) :
    PicardZero.push hd s.inv (PicardZero.push hd s x) = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (DegreeZeroDivisors.push hd s.inv (DegreeZeroDivisors.push hd s D)) : PicardZero k F) = _
  congr 1
  apply Subtype.ext
  exact pairing_divisor_push_inv_push s D.1

theorem pairing_pic0_bij (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) :
    Function.Bijective (PicardZero.push hd s) :=
  ⟨fun x y h => by rw [← pairing_pic0_inv' hd s x, h, pairing_pic0_inv'],
    fun x => ⟨_, pairing_pic0_inv hd s x⟩⟩

theorem pairing_pic0_comm (hd : PlaceDegreeAutInvariant.{u}) (s t : ConstantPreservingAut₃ k F)
    (h : ∀ x, s.σ (t.σ x) = t.σ (s.σ x)) (x : PicardZero k F) :
    PicardZero.push hd s (PicardZero.push hd t x) = PicardZero.push hd t (PicardZero.push hd s x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (DegreeZeroDivisors.push hd s (DegreeZeroDivisors.push hd t D)) : PicardZero k F) =
    QuotientAddGroup.mk (DegreeZeroDivisors.push hd t (DegreeZeroDivisors.push hd s D))
  congr 1
  apply Subtype.ext
  exact pairing_divisor_push_comm s t h D.1

end Push

end

end O
end PadicSections
