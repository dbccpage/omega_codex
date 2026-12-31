import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.Algebraicity

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem division_field_count_of_parts (hXs : PlaceDivisorTenthStatement) (hCn : ThetaFunctionFifthStatement) (hDv : Dv) : DivisionFieldCount.DivisionFieldDegreeBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hT τ z E₁ hτ hE₁ hτE₁ hzE₁ hOvz j hpj x hx
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hkK : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hpm : ¬ p ∣ j ^ 2 := fun d => hpj (hp.dvd_of_dvd_pow d)
  haveI : IsScalarTower K E₁ Ω := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply K k Ω c, IsScalarTower.algebraMap_apply K k E₁ c]; rfl)
  obtain ⟨-, fin, -⟩ := hDv p K k Ω hp hU C.g T hT (j ^ 2) hpm
  set S : Set Ω := (T.fl x : Set Ω) with hSdef
  set E' : IntermediateField E₁ Ω := adjoin E₁ S with hE'
  have hsep : ∀ a ∈ S, IsSeparable E₁ a := by
    intro a ha
    have h1 := hT.o12 (j ^ 2) hpm x a ha
    exact PointFieldSeparableMultiple.sep_up (fun c hc => hzE₁ c (PointFieldSeparableMultiple.fl_nsmul_le_of_sub_mem_lattice T hT hx hc)) h1
  obtain ⟨t, ht⟩ := hT.o5a x
  have heq : E' = adjoin E₁ (t : Set Ω) := by
    refine le_antisymm (adjoin_le_iff.2 fun a ha => ?_) (adjoin_le_iff.2 fun a ha => ?_)
    · have hle : adjoin K (t : Set Ω) ≤ (adjoin E₁ (t : Set Ω)).restrictScalars K :=
        adjoin_le_iff.2 (subset_adjoin E₁ (t : Set Ω))
      have : a ∈ adjoin K (t : Set Ω) := by rw [ht]; exact ha
      exact hle this
    · exact subset_adjoin E₁ S (by rw [hSdef, ← ht]; exact subset_adjoin K _ ha)
  haveI hfin : FiniteDimensional E₁ E' := by
    rw [heq]
    refine finiteDimensional_adjoin fun a ha => (hsep a ?_).isIntegral
    rw [hSdef, ← ht]; exact subset_adjoin K _ ha
  set E : IntermediateField k Ω := E'.restrictScalars k with hEdef
  have hle : E₁ ≤ E := fun c hc => IntermediateField.algebraMap_mem E' ⟨c, hc⟩
  have hxE : ∀ a ∈ T.fl x, a ∈ E := fun a ha => subset_adjoin E₁ S ha
  have hrel := TorsionClassCardBound.rel_eq E₁ S hsep hle
  have hext : ∀ φ : E' →ₐ[E₁] Ω, ∃ σ : Ω ≃ₐ[K] Ω, ∀ a : E', σ a = φ a := by
    intro φ
    let e : E' ≃ₐ[K] E'.restrictScalars K :=
      { toFun := fun a => ⟨a.1, a.2⟩
        invFun := fun a => ⟨a.1, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have htr : Algebra.trdeg K (E'.restrictScalars K) < Cardinal.aleph0 := by
      rw [← e.trdeg_eq]
      have e2 := trdeg_add_eq K E₁ (A := E')
      rw [_root_.trdeg_eq_zero (R := E₁) (A := E'), add_zero] at e2
      rw [← e2]
      exact TranscendenceDegreeBaseChange.trdeg_K hkK E₁ hE₁
    obtain ⟨σ, hσ⟩ := hXs p K k Ω hp hU _ htr ((φ.restrictScalars K).comp e.symm.toAlgHom)
    exact ⟨σ, fun a => hσ (e a)⟩
  have hcard := TorsionClassCardBound.card_le T hT E₁ hzE₁ hx hext
  rw [hCn p K k Ω hp hU C.g T hT (j ^ 2) hpm] at hcard
  have hfin' : FiniteDimensional E₁ (extendScalars hle) := by
    have e3 : extendScalars hle = E' := by ext; rfl
    rw [e3]; exact hfin
  refine ⟨E, hle, FunctionFieldExtension.funField_up hk E₁ E hle hE₁ hfin', hxE, ?_, ?_⟩
  · rw [hrel]
    refine hcard.trans (le_of_eq ?_)
    rw [← pow_mul]; ring_nf
  · intro a ha
    exact AlgebraicOfIntegral.alg_of_int E₁ hE₁ hτE₁ hτ (hsep a ha).isIntegral

end PadicSections.G.Mv
