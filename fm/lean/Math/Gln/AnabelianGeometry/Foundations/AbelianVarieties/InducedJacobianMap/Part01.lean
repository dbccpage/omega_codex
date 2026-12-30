import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_fixes_base_functions {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (f : C.F) (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) : (C.lift σ).σ f = f := by
  have hl := h0.2.2.2.2.2.2.1 σ
  have key : Set.EqOn (C.lift σ).σ.toRingHom (RingHom.id C.F)
      ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (k0 K k Ω : Set Ω)) := by
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hl.2 x hx
    · change (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
      rw [hl.1 a, hσ a ha]
  exact RingHom.eqOn_field_closure key hf

theorem lift_comm_rational_aut {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (f : C.F) :
    (C.lift σ).σ (γ f) = γ ((C.lift σ).σ f) := by
  have hl := h0.2.2.2.2.2.2.1 σ
  have htop : Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField K Ω) : Set Ω)) = ⊤ :=
    h0.2.2.2.2.1
  have e : ((C.lift σ).σ.toRingHom.comp γ.toRingEquiv.toRingHom) =
      (γ.toRingEquiv.toRingHom.comp (C.lift σ).σ.toRingHom) := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top htop
    rintro x (hx | ⟨a, -, rfl⟩)
    · have h1 : x ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hx)
      have h2 : γ x ∈ C.FunctionSubfieldOver (k0 K k Ω) := (hγ x).1 h1
      change (C.lift σ).σ (γ x) = γ ((C.lift σ).σ x)
      rw [lift_fixes_base_functions h0 σ hσ _ h2, hl.2 x hx]
    · change (C.lift σ).σ (γ (algebraMap Ω C.F a)) = γ ((C.lift σ).σ (algebraMap Ω C.F a))
      rw [AlgEquiv.commutes, hl.1 a, AlgEquiv.commutes]
  exact congrArg (fun φ : C.F →+* C.F => φ f) e

theorem lift_symm_comm_aut_symm {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (f : C.F) :
    (C.lift σ).σ.symm (γ.symm f) = γ.symm ((C.lift σ).σ.symm f) := by
  apply (C.lift σ).σ.injective
  apply γ.injective
  rw [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← lift_comm_rational_aut h0 σ hσ hγ,
    AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem gp_place_push_comm {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (V : C.CurvePlace₂) :
    C.gp σ (B.HPlace.push (ka γ) V) = B.HPlace.push (ka γ) (C.gp σ V) := by
  apply Subtype.ext
  ext x
  simp only [Cv.gp, B.HPlace.push, ValuationSubring.mem_comap]
  change γ.symm ((C.lift σ).σ.symm x) ∈ V.1 ↔ (C.lift σ).σ.symm (γ.symm x) ∈ V.1
  rw [lift_symm_comm_aut_symm h0 σ hσ hγ]

theorem gs_divisor_push_comm {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (D : C.Dv) :
    C.gs σ (B.HDiv.push (ka γ) D) = B.HDiv.push (ka γ) (C.gs σ D) := by
  simp only [Cv.gs, B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact gp_place_push_comm h0 σ hσ hγ V

end A

end PadicSections.G.Mv
