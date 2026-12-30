import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem LSp_mul_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (D E : C.Dv) :
    B.LSp D * B.LSp E ≤ B.LSp (D + E) := by
  refine Submodule.mul_le.2 (fun f hf g hg => ?_)
  rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃] at hf hg ⊢
  intro V t ht
  have h0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

theorem LSp_pow_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (D : C.Dv) :
    ∀ n : ℕ, 1 ≤ n → B.LSp D ^ n ≤ B.LSp (n • D) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, one_nsmul]
  | succ n hn ih =>
    rw [pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (LSp_mul_le _ _)

def CanonicalGenerationInductiveStep : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, IsNonHyperellipticGenusGeThree C →
    ∃ n₁ : ℕ, ∀ n ≥ n₁, B.LSp ((n + 1) • Δ.K₀) ≤ B.LSp Δ.K₀ * B.LSp (n • Δ.K₀)

def CanonicalGenerationLargeDegree : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, IsNonHyperellipticGenusGeThree C →
    ∀ n₁ : ℕ, ∃ n ≥ n₁, 1 ≤ n ∧ B.LSp (n • Δ.K₀) ≤ B.LSp Δ.K₀ ^ n

theorem curveFieldExtension_of_canonicalGeneration (hS : CanonicalGenerationInductiveStep) (hB : CanonicalGenerationLargeDegree) : CurveFieldExtensionProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hN
  obtain ⟨n₁, h₁⟩ := hS p K k Ω hp hU C hC Δ hN
  obtain ⟨n₀, hn₀, h1, h₀⟩ := hB p K k Ω hp hU C hC Δ hN n₁
  refine ⟨n₀, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact le_antisymm h₀ (LSp_pow_le _ n₀ h1)
  | succ n hn ih =>
    refine le_antisymm ?_ (LSp_pow_le _ (n + 1) (by omega))
    calc B.LSp ((n + 1) • Δ.K₀) ≤ B.LSp Δ.K₀ * B.LSp (n • Δ.K₀) := h₁ n (by omega)
      _ = B.LSp Δ.K₀ ^ (n + 1) := by rw [ih, pow_succ']

end PadicSections.G.Mv
