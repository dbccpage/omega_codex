import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SpectralTheory.L1Bound

open MeasureTheory Filter Complex
open scoped Classical ComplexConjugate BoundedContinuousFunction Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricOperatorParseval
open GeneralLinearForms.IwahoriForms

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
theorem riesz (b : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (hb : ∀ y, b y y = 0 → y = 0) (l : E →ₗ[ℂ] ℂ) : ∃ ξ, ∀ y, l y = b y ξ := by
  set B := Module.finBasis ℂ E with hB
  set Gm : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ := fun i j => b (B i) (B j) with hG
  have hval : ∀ (w : Fin (Module.finrank ℂ E) → ℂ) i, b (B i) (∑ j, conj (w j) • B j) = (Gm.mulVec w) i := by
    intro w i
    rw [map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, Complex.conj_conj, smul_eq_mul, mul_comm]
  have hinj : Function.Injective Gm.mulVec := by
    intro w w' hww
    have h0 : Gm.mulVec (w - w') = 0 := by rw [Matrix.mulVec_sub, hww, sub_self]
    set ξ := ∑ j, conj ((w - w') j) • B j with hξ
    have h1 : b.flip ξ = 0 := B.ext fun i => by
      rw [LinearMap.flip_apply, hval, h0]; rfl
    have h2 : ξ = 0 := hb ξ (by have := LinearMap.congr_fun h1 ξ; simpa using this)
    have h3 := (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun j => conj ((w - w') j)) h2
    funext j
    have h4 := h3 j
    rw [map_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    exact h4
  have hsurj : Function.Surjective Gm.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨w, hw⟩ := hsurj fun i => l (B i)
  refine ⟨∑ j, conj (w j) • B j, fun y => ?_⟩
  have h5 : l = b.flip (∑ j, conj (w j) • B j) := B.ext fun i => by
    rw [LinearMap.flip_apply, hval, hw]
  rw [h5, LinearMap.flip_apply]

end

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (V : Submodule ℂ (X →ᵇ ℂ)) (A : V →ₗ[ℂ] V) (C : ℝ)

theorem hdef (hbd : ∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) (c : ℂ) (hc : c ≠ 0) (e : V) (he : A e = c • e) (h0 : SquareNormIntegral μ e.1 = 0) : e = 0 := by
  have h1 := hbd e
  rw [l1_zero μ e.1 h0, mul_zero] at h1
  have h2 : (A e).1 = 0 := norm_le_zero_iff.mp h1
  have h3 : A e = 0 := Subtype.ext h2
  rw [he] at h3
  exact (smul_eq_zero.mp h3).resolve_left hc

theorem conj_eigenvalue_eq_of_symmetric (hbd : ∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) (hsym : ∀ φ ψ : V, ip μ (A φ).1 ψ.1 = ip μ φ.1 (A ψ).1) (c : ℂ) (hc : c ≠ 0) (e : V) (he : A e = c • e) (h0 : e ≠ 0) : conj c = c := by
  have h1 := hsym e e
  rw [he] at h1
  have h2 : ((c • e : V) : X →ᵇ ℂ) = c • e.1 := rfl
  rw [h2, boundedInner_smul_left, boundedInner_smul_right, boundedInner_self_eq_squareNormIntegral] at h1
  have h3 : (SquareNormIntegral μ e.1 : ℂ) ≠ 0 := by
    intro h; exact h0 (hdef μ V A C hbd c hc e he (by exact_mod_cast h))
  exact (mul_right_cancel₀ h3 h1).symm

theorem inner_eigenvectors_eq_zero_of_symmetric (hbd : ∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) (hsym : ∀ φ ψ : V, ip μ (A φ).1 ψ.1 = ip μ φ.1 (A ψ).1) (c c' : ℂ) (hc' : c' ≠ 0) (hcc : c ≠ c') (e e' : V)
    (he : A e = c • e) (he' : A e' = c' • e') : ip μ e.1 e'.1 = 0 := by
  by_cases h0 : e' = 0
  · rw [h0]; exact boundedInner_zero_right μ _
  have h1 := hsym e e'
  rw [he, he'] at h1
  have h2 : ((c • e : V) : X →ᵇ ℂ) = c • e.1 := rfl
  have h3 : ((c' • e' : V) : X →ᵇ ℂ) = c' • e'.1 := rfl
  rw [h2, h3, boundedInner_smul_left, boundedInner_smul_right, conj_eigenvalue_eq_of_symmetric μ V A C hbd hsym c' hc' e' he' h0] at h1
  have h4 : (c - c') * ip μ e.1 e'.1 = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hcc)

theorem exists_eigenspace_projection (hbd : ∀ φ : V, ‖(A φ).1‖ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ) (c : ℂ) (hc : c ≠ 0) (hfd : FiniteDimensional ℂ (Module.End.eigenspace A c)) (φ : V) :
    ∃ p : V, A p = c • p ∧ ∀ e : V, A e = c • e → ip μ e.1 (φ.1 - p.1) = 0 := by
  set b : Module.End.eigenspace A c →ₗ[ℂ] Module.End.eigenspace A c →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun e e' => ip μ e.1.1 e'.1.1)
    (fun e₁ e₂ e' => boundedInner_add_left μ _ _ _) (fun a e e' => boundedInner_smul_left μ a _ _) (fun e e₁ e₂ => boundedInner_add_right μ _ _ _) (fun a e e' => boundedInner_smul_right μ a _ _) with hb
  set l : Module.End.eigenspace A c →ₗ[ℂ] ℂ := { toFun := fun e => ip μ e.1.1 φ.1, map_add' := fun e₁ e₂ => boundedInner_add_left μ _ _ _, map_smul' := fun a e => boundedInner_smul_left μ a _ _ } with hl
  obtain ⟨ξ, hξ⟩ := riesz b (fun y hy => by
    have h1 : ip μ y.1.1 y.1.1 = 0 := hy
    rw [boundedInner_self_eq_squareNormIntegral] at h1
    exact Subtype.ext (hdef μ V A C hbd c hc y.1 (Module.End.mem_eigenspace_iff.mp y.2) (by exact_mod_cast h1))) l
  refine ⟨ξ.1, Module.End.mem_eigenspace_iff.mp ξ.2, fun e he => ?_⟩
  have h2 : ip μ e.1 φ.1 = ip μ e.1 ξ.1.1 := hξ ⟨e, Module.End.mem_eigenspace_iff.mpr he⟩
  rw [boundedInner_sub_right, h2, sub_self]

end GeneralLinearForms.Proofs₂.SymmetricOperatorParseval
