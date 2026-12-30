import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models

noncomputable section

namespace PadicSections
namespace G
namespace ModelPlaceTransport

open B UltralimitFunctionField

theorem kEq {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (σ : E ≃+* E') (h : Set.range (fun c : K => σ (algebraMap K E c)) = Set.range (algebraMap K E')) :
    ∃ τ : K ≃+* K, ∀ c, σ (algebraMap K E c) = algebraMap K E' (τ c) := by
  classical
  have h1 : ∀ c, ∃ d, σ (algebraMap K E c) = algebraMap K E' d := fun c => by
    have : σ (algebraMap K E c) ∈ Set.range (algebraMap K E') := h ▸ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := this; exact ⟨d, hd.symm⟩
  choose f hf using h1
  have inj' := (algebraMap K E').injective
  let fr : K →+* K :=
    { toFun := f
      map_one' := inj' (by rw [← hf, map_one, map_one, map_one])
      map_mul' := fun a b => inj' (by rw [← hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj' (by rw [← hf, map_zero, map_zero, map_zero])
      map_add' := fun a b => inj' (by rw [← hf, map_add, map_add, map_add, hf, hf]) }
  have bij : Function.Bijective fr := by
    refine ⟨fun a b hab => ?_, fun d => ?_⟩
    · apply (algebraMap K E).injective
      apply σ.injective
      rw [hf, hf]; exact congrArg _ hab
    · have : algebraMap K E' d ∈ Set.range (fun c : K => σ (algebraMap K E c)) := h ▸ ⟨d, rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, inj' ((hf c).symm.trans hc)⟩
  exact ⟨RingEquiv.ofBijective fr bij, fun c => hf c⟩

variable {k1 KK L1 Sf k1' KK' L1' Sf' : Type} [Field k1] [Field KK] [Field L1] [Field Sf]
  [Algebra k1 L1] [Algebra KK Sf] [Algebra L1 Sf]
  [Field k1'] [Field KK'] [Field L1'] [Field Sf'] [Algebra k1' L1'] [Algebra KK' Sf'] [Algebra L1' Sf']

theorem mem_place_iff_of_lies_over (hC1' : ∀ x : HPlace k1' L1', ∃! V : HPlace KK' Sf', Over x V) (thK : KK ≃+* KK')
    (thL : Sf ≃+* Sf') (thL1 : L1 ≃+* L1') (hK : ∀ c, thL (algebraMap KK Sf c) = algebraMap KK' Sf' (thK c))
    (hL : ∀ x, thL (algebraMap L1 Sf x) = algebraMap L1' Sf' (thL1 x))
    (x1 : HPlace k1 L1) (x1' : HPlace k1' L1') (hx : ∀ y, y ∈ x1.1 ↔ thL1 y ∈ x1'.1)
    (V : HPlace KK Sf) (hV : Over x1 V) (V' : HPlace KK' Sf') (hV' : Over x1' V') :
    ∀ z, z ∈ V.1 ↔ thL z ∈ V'.1 := by
  have hKs : ∀ c, thL.symm (algebraMap KK' Sf' c) = algebraMap KK Sf (thK.symm c) := fun c => by
    apply thL.injective; rw [RingEquiv.apply_symm_apply, hK, RingEquiv.apply_symm_apply]
  have hLs : ∀ y, thL.symm (algebraMap L1' Sf' y) = algebraMap L1 Sf (thL1.symm y) := fun y => by
    apply thL.injective; rw [RingEquiv.apply_symm_apply, hL, RingEquiv.apply_symm_apply]
  let W : HPlace KK' Sf' := ⟨V.1.comap (thL.symm : Sf' →+* Sf), fun c => by
      show thL.symm (algebraMap KK' Sf' c) ∈ V.1
      rw [hKs]; exact V.2.1 _,
    fun h => V.2.2 (by
      ext a
      simp only [ValuationSubring.mem_top, iff_true]
      have : thL a ∈ V.1.comap (thL.symm : Sf' →+* Sf) := by rw [h]; exact ValuationSubring.mem_top _
      simpa using this)⟩
  have hW : Over x1' W := by
    ext y
    change thL.symm (algebraMap L1' Sf' y) ∈ V.1 ↔ y ∈ x1'.1
    rw [hLs]
    have := congrArg (fun S : ValuationSubring L1 => thL1.symm y ∈ S) hV
    simp only [ValuationSubring.mem_comap] at this
    rw [this, hx, RingEquiv.apply_symm_apply]
  have hWV : W = V' := ((hC1' x1').unique hW hV')
  intro z
  rw [← hWV]
  change z ∈ V.1 ↔ thL.symm (thL z) ∈ V.1
  rw [RingEquiv.symm_apply_apply]

end ModelPlaceTransport
end G
end PadicSections
