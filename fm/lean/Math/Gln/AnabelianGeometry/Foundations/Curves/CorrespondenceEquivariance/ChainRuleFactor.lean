import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ScalingDerivation

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

noncomputable def AutomorphismDerivativeFactor {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F) : C.F :=
  γ⁻¹ (Δ.dr (γ Δ.t₀))

section
variable (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
  (Δ : CoordinateDerivation₂ C) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
include hDe2 hp hU hC hγ

theorem automorphismDerivativeFactor_mem_functionsOver : AutomorphismDerivativeFactor Δ γ ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
  have ht0 : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  exact ((inv_mem_rationalAutomorphisms hγ) _).1
    (((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 _ ((hγ _).1 ht0))

theorem automorphismDerivativeFactor_ne : AutomorphismDerivativeFactor Δ γ ≠ 0 := by
  unfold AutomorphismDerivativeFactor
  exact (map_ne_zero _).2 (deriv_aut_coordinate_ne_zero hDe2 p k hp hU hC Δ γ)

theorem formAction_eq_mul_automorphismDerivativeFactor (x : C.F) : Δ.sh γ x = γ (x * AutomorphismDerivativeFactor Δ γ) := by
  simp [CoordinateDerivation₂.sh, AutomorphismDerivativeFactor, map_mul, AlgEquiv.aut_inv]

theorem derivation_automorphism_chain_rule (f : C.F) : Δ.dr (γ f) = γ (Δ.dr f * AutomorphismDerivativeFactor Δ γ) := by
  rw [dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ f, ← formAction_eq_mul_automorphismDerivativeFactor hDe2 hp hU hC Δ hγ, CoordinateDerivation₂.sh]

theorem fl_of_fl_push {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 K k Ω) P) {D₂ : Ω → Ω}
    (hF : IsDerivationOnValuesAt C (k0 K k Ω) (B.HPlace.push (ka γ) P) Δ.dr D₂) :
    IsDerivationOnValuesAt C (k0 K k Ω) P Δ.dr (fun a => (C.vl P (AutomorphismDerivativeFactor Δ γ))⁻¹ * D₂ a) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hdr := fun f hf => ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 f hf
  have hc := automorphismDerivativeFactor_mem_functionsOver hDe2 hp hU hC Δ hγ
  have hv := value_ne_zero_of_generic hC hP hc (automorphismDerivativeFactor_ne hDe2 hp hU hC Δ hγ)
  intro f hf
  have h1 := hF (γ f) ((hγ f).1 hf)
  rw [vl_push_apply, derivation_automorphism_chain_rule hDe2 hp hU hC Δ hγ, vl_push_apply,
    PlaceValueLinearity.value_mul₃ C hC.1 P _ _ (mem_place_of_generic hP (hdr f hf)) (mem_place_of_generic hP hc)] at h1
  show _ * _ = _
  rw [h1, mul_comm (C.vl P (Δ.dr f)), inv_mul_cancel_left₀ hv]

end

end PadicSections.G.Mv
