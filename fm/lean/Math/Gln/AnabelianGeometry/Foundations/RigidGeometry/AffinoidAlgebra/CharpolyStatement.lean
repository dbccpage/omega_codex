import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.CharpolyWeierstrass
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def TateCharpolyWeierstrassRelation : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, C.co x j n ∈ k'.1) → x ∈ C.A →
  ∃ (w : F) (g : Polynomial K) (m : ℕ), w ≠ 0 ∧ X.ex w ∈ C.A ∧ (∀ i, g.coeff i ∈ C.A) ∧ x ^ m * (X.ex w + x * g.eval x) = 0
def ExistsMulWithPolesAtCentres : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (w : F), w ≠ 0 → X.ex w ∈ C.A →
  ∃ h : F, h ≠ 0 ∧ X.ex h ∈ C.A ∧ ∃ N : ℕ, ∀ j n, n < -(N : ℤ) → C.co (X.ex (h * w)) j n = 0
theorem affinoidCharpolyRelation_of (h0 : TateCharpolyWeierstrassRelation) (hH : ExistsMulWithPolesAtCentres) : AffinoidCharpolyRelation := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc hA
  obtain ⟨w, g, m, hw, hwA, hg, he⟩ := h0 l Ω κ F b M k r D K τ C X k' x hc hA
  obtain ⟨h, hh, hhA, N, hN⟩ := hH l Ω κ F b M k r D K τ C X w hw hwA
  refine ⟨h * w, Polynomial.C (X.ex h) * g, m, mul_ne_zero hh hw, ?_, ⟨N, hN⟩, ?_, ?_⟩
  · rw [map_mul]; exact C.A.mul_mem hhA hwA
  · intro i; rw [Polynomial.coeff_C_mul]; exact C.A.mul_mem hhA (hg i)
  · rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
    calc x ^ m * (X.ex h * X.ex w + x * (X.ex h * g.eval x)) = X.ex h * (x ^ m * (X.ex w + x * g.eval x)) := by ring
      _ = 0 := by rw [he, mul_zero]
end PadicSections.G.LocalCurveModels
