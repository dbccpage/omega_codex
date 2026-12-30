import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ActionOnForms

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem valuation_push_eq_iff {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (a b : C.F) :
    (B.HPlace.push (ka γ) V).1.valuation (γ a) = (B.HPlace.push (ka γ) V).1.valuation (γ b) ↔
      V.1.valuation a = V.1.valuation b :=
  ⟨fun h => le_antisymm ((valuation_push_le_iff γ V a b).1 h.le) ((valuation_push_le_iff γ V b a).1 h.ge),
    fun h => le_antisymm ((valuation_push_le_iff γ V a b).2 h.le) ((valuation_push_le_iff γ V b a).2 h.ge)⟩

theorem localEquations_of_push {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {E : IntermediateField K Ω} (hE : k0 K k Ω ≤ E) {X : C.Dv} {g : C.CurvePlace₂ → C.F}
    (hg : IsLocalEquationFamilyOver C E (B.HDiv.push (ka γ) X) g) :
    IsLocalEquationFamilyOver C E X (fun V => γ⁻¹ (g (B.HPlace.push (ka γ) V))) := by
  intro V
  refine ⟨aut_mem_functions_of_rational (inv_mem_rationalAutomorphisms hγ) hE _ (hg _).1, fun τ hτ => ?_⟩
  have h1 := (hg (B.HPlace.push (ka γ) V)).2 (γ τ) (isUnif_push_aut γ hτ)
  rw [B.HDiv.push_apply] at h1
  have e : g (B.HPlace.push (ka γ) V) = γ (γ⁻¹ (g (B.HPlace.push (ka γ) V))) := by
    simp [AlgEquiv.aut_inv]
  rw [e, ← map_zpow₀, ← map_zpow₀ γ] at h1
  rw [← map_zpow₀]
  exact (valuation_push_eq_iff γ V _ _).1 h1

theorem lf_conj_automorphism {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {E : IntermediateField K Ω} (hE : k0 K k Ω ≤ E) {D : Ω → Ω} {δ : C.F → C.F}
    (hL : IsDerivationLiftToFunctions C E D δ) : IsDerivationLiftToFunctions C E D (fun f => γ⁻¹ (δ (γ f))) := by
  have hi := inv_mem_rationalAutomorphisms hγ
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hL.1 (γ a) (aut_mem_functions_of_rational hγ hE a ha) (γ b) (aut_mem_functions_of_rational hγ hE b hb)
    refine ⟨aut_mem_functions_of_rational hi hE _ h1, ?_, ?_⟩
    · simp only [map_add, h2]
    · simp only [map_mul, h3, map_add]
      simp [AlgEquiv.aut_inv]
  · simp only [AlgEquiv.commutes, hL.2 a ha]

theorem support_push_automorphism {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (X : C.Dv) :
    (B.HDiv.push (ka γ) X).support = X.support.image (B.HPlace.push (ka γ)) := by
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_support_of_injective (B.HPlace.push_injective _) X

theorem av_push_eq_av_conj {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F)
    (hrs : ∀ (V : C.CurvePlace₂) (x : C.F), Δ.rs (B.HPlace.push (ka γ) V) (Δ.sh γ x) = Δ.rs V x)
    (δ : C.F → C.F) (X : C.Dv) (g : C.CurvePlace₂ → C.F) (h : C.F) :
    Δ.av δ 0 (B.HDiv.push (ka γ) X) g (Δ.sh γ h) =
      Δ.av (fun f => γ⁻¹ (δ (γ f))) 0 X (fun V => γ⁻¹ (g (B.HPlace.push (ka γ) V))) h := by
  unfold CoordinateDerivation₂.av
  rw [support_push_automorphism, Finset.sum_image (fun x _ y _ hxy => B.HPlace.push_injective _ hxy)]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← hrs V]
  congr 1
  simp [CoordinateDerivation₂.sh, AlgEquiv.aut_inv, mul_assoc]

end PadicSections.G.Mv
