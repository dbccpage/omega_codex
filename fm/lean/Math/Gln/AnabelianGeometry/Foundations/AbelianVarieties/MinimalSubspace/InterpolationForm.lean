import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FiniteFamilies
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.InterpolationCoefficients

noncomputable section

open Classical Matrix

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanOfInterpolation

def RpE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ (V : Type) (r d : ℕ) (G : Fin r → S.X → V → Ω) (φ : Fin d → V → Ω) (α : Fin d → V),
    (Matrix.of fun i j => φ i (α j)).det ≠ 0 ∧ (∀ i j, φ i (α j) ∈ k0 K k Ω) ∧
    (∀ i j, S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x (α j))) ∧ (∀ i x, G i x ∈ Submodule.span Ω (Set.range φ)) ∧
    ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
      ∃ (v : V) (c : Fin r → Ω), (∀ i, c i ∈ L) ∧ (∀ j, φ j v ∈ L) ∧ ∀ x, Ψ x = ∑ i, c i * G i x v

def RpB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
    ∃ (V : Type) (r d : ℕ) (G : Fin r → S.X → V → Ω) (φ : Fin d → V → Ω) (α : Fin d → V),
      r ≤ Module.finrank Ω (U a D) ∧ d ≤ (S.m ^ 2 + c) ^ h ∧
      (Matrix.of fun i j => φ i (α j)).det ≠ 0 ∧ (∀ i j, φ i (α j) ∈ k0 K k Ω) ∧
      (∀ i j, S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x (α j))) ∧ (∀ i x, G i x ∈ Submodule.span Ω (Set.range φ)) ∧
      ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U 1 L Ψ →
        ∃ (v : V) (c : Fin r → Ω), (∀ i, c i ∈ L) ∧ (∀ j, φ j v ∈ L) ∧ ∀ x, Ψ x = ∑ i, c i * G i x v

theorem span_of_interp {K Ω X V : Type} [Field K] [Field Ω] [Algebra K Ω] (L0 : IntermediateField K Ω)
    {r d : ℕ} (G : Fin r → X → V → Ω) (φ : Fin d → V → Ω) (α : Fin d → V)
    (hdet : (Matrix.of fun i j => φ i (α j)).det ≠ 0) (hα : ∀ i j, φ i (α j) ∈ L0)
    (hG : ∀ i x, G i x ∈ Submodule.span Ω (Set.range φ))
    (L : IntermediateField K Ω) (hL : L0 ≤ L) (Ψ : X → Ω) (v : V) (c : Fin r → Ω) (hc : ∀ i, c i ∈ L)
    (hv : ∀ j, φ j v ∈ L) (hΨ : ∀ x, Ψ x = ∑ i, c i * G i x v) :
    Ψ ∈ Submodule.span L (Set.range fun k : Fin (r * d) =>
      fun x => G (finProdFinEquiv.symm k).1 x (α (finProdFinEquiv.symm k).2)) := by
  set M : Matrix (Fin d) (Fin d) Ω := Matrix.of fun i j => φ i (α j)
  have hlam : ∀ j, (M⁻¹ *ᵥ fun i => φ i v) j ∈ L := fun j =>
    InterpolationCoefficients.coeff_mem L φ α hdet (fun i j => hL (hα i j)) v hv j
  have hfun : Ψ = ∑ i, ∑ j, (⟨c i * (M⁻¹ *ᵥ fun i => φ i v) j, mul_mem (hc i) (hlam j)⟩ : L) •
      (fun x => G i x (α j)) := by
    funext x
    rw [hΨ x]
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [InterpolationCoefficients.interp φ α hdet (G i x) (hG i x) v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.smul_def]
    simp only [smul_eq_mul]
    ring
  rw [hfun]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨finProdFinEquiv (i, j), ?_⟩
  simp

end SpanOfInterpolation

end PadicSections.G.Mv
