import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.VanishingReduction
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ExactFormPrimitiveBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ f : C.F, Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • C.PlaceSumDivisor₂ Q) →
    ∃ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), Δ.dr h = Δ.dr f

def ExactFormVanishingGeneric : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), Δ.dr h ∈ Δ.FormsWithBoundedPoles (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P)) → Δ.dr h = 0

theorem sumOfPoints_nonneg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (P : Fin C.g → C.CurvePlace₂) : 0 ≤ C.PlaceSumDivisor₂ P := by
  unfold Cv.PlaceSumDivisor₂
  exact Finset.sum_nonneg fun j _ => by
    intro V
    rw [Finsupp.single_apply]
    split_ifs <;> simp

theorem noExactFormGenericPoints_of_primitiveBound (h1 : ExactFormPrimitiveBound) (h2 : ExactFormVanishingGeneric) : NoExactFormGenericPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC Δ Q hQ P hP f hf
  have hle : Δ.K₀ + p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) ≤ Δ.K₀ + p • C.PlaceSumDivisor₂ Q := by
    intro V
    have := sumOfPoints_nonneg C P V
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    nlinarith
  have hf' : Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • C.PlaceSumDivisor₂ Q) := by
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hf ⊢
    rw [mem_riemannRochSpace_iff₂] at hf ⊢
    exact inRiemannRoch_mono hle hf
  obtain ⟨h, hh, he⟩ := h1 p K k Ω hp hUm C hC Δ Q hQ f hf'
  rw [← he] at hf ⊢
  exact h2 p K k Ω hp hUm C hC Δ Q hQ P hP h hh hf

end PadicSections.G
