import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.GaloisActionForms

noncomputable section

open Classical

namespace PadicSections.G.CartierIterateStablePart

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
  (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
include hTn2 hCa0 hp hU h1 h2

theorem cartierTensor_iterate_pow_smul (e : ℕ) (r : Ω) (t : TensorFunctionField C₁ C₂) :
    (C2 p Δ₁ Δ₂)^[e] (r ^ (p ^ e) • t) = r • (C2 p Δ₁ Δ₂)^[e] t := by
  induction e generalizing r t with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, c2_semi hTn2 hCa0 hp hU h1 h2, ih,
      Function.iterate_succ_apply]

theorem tensorCartier_iterate_pow_tmul_mul (e : ℕ) (g : C₁.F) (g' : C₂.F) (t : TensorFunctionField C₁ C₂) :
    (C2 p Δ₁ Δ₂)^[e] (((g ^ (p ^ e)) ⊗ₜ[Ω] (g' ^ (p ^ e))) * t) =
      (g ⊗ₜ[Ω] g') * (C2 p Δ₁ Δ₂)^[e] t := by
  induction e generalizing g g' t with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, pow_mul, c2_mul hTn2 hCa0 hp hU h1 h2, ih,
      Function.iterate_succ_apply]

omit hTn2 hCa0 hp hU h1 h2 in
theorem tensorCartier_iterate_add (e : ℕ) (x y : TensorFunctionField C₁ C₂) :
    (C2 p Δ₁ Δ₂)^[e] (x + y) = (C2 p Δ₁ Δ₂)^[e] x + (C2 p Δ₁ Δ₂)^[e] y := by
  induction e generalizing x y with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

omit hTn2 hCa0 hp hU h1 h2 in
theorem tensorCartier_iterate_zero (e : ℕ) : (C2 p Δ₁ Δ₂)^[e] (0 : TensorFunctionField C₁ C₂) = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem add_mem_stablePart (D : C₁.Dv × C₂.Dv) {t t' : TensorFunctionField C₁ C₂} (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D)
    (ht' : t' ∈ StableTensorDifferentials p Δ₁ Δ₂ D) : t + t' ∈ StableTensorDifferentials p Δ₁ Δ₂ D := by
  intro e
  obtain ⟨s, hs, rfl⟩ := ht e
  obtain ⟨s', hs', e'⟩ := ht' e
  refine ⟨s + s', add_mem hs hs', ?_⟩
  rw [← e']
  exact tensorCartier_iterate_add Δ₁ Δ₂ e s s'

theorem smul_mem_stablePart (D : C₁.Dv × C₂.Dv) (ω : Ω) {t : TensorFunctionField C₁ C₂} (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D) :
    ω • t ∈ StableTensorDifferentials p Δ₁ Δ₂ D := by
  intro e
  obtain ⟨s, hs, e'⟩ := ht e
  refine ⟨ω ^ (p ^ e) • s, Submodule.smul_mem _ _ hs, ?_⟩
  rw [cartierTensor_iterate_pow_smul hTn2 hCa0 hp hU h1 h2, e']

theorem zero_mem_stablePart (D : C₁.Dv × C₂.Dv) : (0 : TensorFunctionField C₁ C₂) ∈ StableTensorDifferentials p Δ₁ Δ₂ D :=
  fun e => ⟨0, zero_mem _, tensorCartier_iterate_zero Δ₁ Δ₂ e⟩

theorem mem_stablePart_of_mem_span (D : C₁.Dv × C₂.Dv) {t : TensorFunctionField C₁ C₂}
    (ht : t ∈ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D := by
  induction ht using Submodule.span_induction with
  | mem t ht => exact ht
  | zero => exact zero_mem_stablePart hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D
  | add t t' _ _ h h' => exact add_mem_stablePart hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D h h'
  | smul ω t _ h => exact smul_mem_stablePart hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D ω h

omit hTn2 hCa0 hp hU h1 h2 in
theorem mem_biforms_of_mem_stablePart (D : C₁.Dv × C₂.Dv) {t : TensorFunctionField C₁ C₂} (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D) :
    t ∈ TensorDifferentials Δ₁ Δ₂ D := by
  obtain ⟨s, hs, rfl⟩ := ht 0
  simpa using hs

theorem tensorCartier_mem_stablePart (D : C₁.Dv × C₂.Dv) {t : TensorFunctionField C₁ C₂} (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ (p • D)) :
    C2 p Δ₁ Δ₂ t ∈ StableTensorDifferentials p Δ₁ Δ₂ D := by
  intro e
  obtain ⟨s, hs, rfl⟩ := ht e
  refine ⟨C2 p Δ₁ Δ₂ s, tensorCartier_mem_biforms hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ _ s ?_, ?_⟩
  · rwa [smul_comm p (p ^ e) D]
  · rw [← Function.iterate_succ_apply (C2 p Δ₁ Δ₂), Function.iterate_succ_apply']

end PadicSections.G.CartierIterateStablePart
