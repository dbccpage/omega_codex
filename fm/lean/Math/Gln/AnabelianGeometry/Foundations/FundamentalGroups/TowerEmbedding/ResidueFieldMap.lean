import Mathlib

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_algHom_apply_eq_of_normal {L Mb Eb E : Type} [Field L] [Field Mb] [Field Eb] [Field E] [Algebra L Mb]
    [Algebra L Eb] [Algebra L E] [Normal L Eb] (ε : Eb →ₐ[L] Mb) (κ : E →ₐ[L] Mb)
    (j : Eb →ₐ[L] E) (y : Eb) : ∃ e : E, κ e = ε y := by
  let E0 : IntermediateField L Mb := ε.fieldRange
  let eε : Eb ≃ₐ[L] E0 := AlgEquiv.ofInjectiveField ε
  have : Normal L E0 := Normal.of_algEquiv eε
  let f : E0 →ₐ[L] Mb := (κ.comp j).comp eε.symm.toAlgHom
  have hN := AlgHom.fieldRange_of_normal (E := E0) f
  have hy : ε y ∈ f.fieldRange := by rw [hN]; exact ⟨y, rfl⟩
  obtain ⟨w, hw⟩ := hy
  exact ⟨j (eε.symm w), hw⟩

theorem exists_residueField_hom_compatible {E' M Eb Mb : Type} [Field E'] [Field M] [Algebra E' M] [Field Eb] [Field Mb]
    (BE : ValuationSubring E') (BM : ValuationSubring M)
    (hBE : ∀ a : E', a ∈ BE ↔ algebraMap E' M a ∈ BM)
    (resE : BE →+* Eb) (hresEs : Function.Surjective resE)
    (hresE0 : ∀ b : BE, resE b = 0 ↔ BE.valuation (b : E') < 1)
    (resM : BM →+* Mb) (hresM0 : ∀ b : BM, resM b = 0 ↔ BM.valuation (b : M) < 1)
    (hval : ∀ x : E', BE.valuation x < 1 ↔ BM.valuation (algebraMap E' M x) < 1) :
    ∃ ε : Eb →+* Mb, ∀ b : BE, ε (resE b) = resM ⟨algebraMap E' M b, (hBE b).1 b.2⟩ := by
  let incl : BE →+* BM :=
    ((algebraMap E' M).comp BE.subtype).codRestrict BM.toSubring (fun b => (hBE b).1 b.2)
  let ρ : BE →+* Mb := resM.comp incl
  have hker : RingHom.ker resE ≤ RingHom.ker ρ := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    rw [hresE0, hval] at hb
    exact (hresM0 _).2 hb
  exact ⟨resE.liftOfSurjective hresEs ⟨ρ, hker⟩, fun b =>
    RingHom.liftOfSurjective_comp_apply resE hresEs ⟨ρ, hker⟩ b⟩

end G
end PadicSections
