import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.ExactValuation
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.LeibnizPoleBound
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.RiemannRochMonotoneConstantValuation

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.UniformizerExactValuation PadicSections.G.LeibnizPoleValuation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem cdr [IsAlgClosed Ω] (C₀ : Cv K Ω) (hFF : IsFunField Ω C₀.F) (Δ : CoordinateDerivation₂ C₀)
    (hdb : ∀ (V : C₀.CurvePlace₂) (τ : C₀.F), IsUnif V τ → ∀ f ∈ V.1,
      V.1.valuation (Δ.dr f) ≤ V.1.valuation (Δ.dr τ))
    (V : C₀.CurvePlace₂) (c : C₀.F) (hc : ∀ τ, IsUnif V τ → V.1.valuation c ≤ V.1.valuation τ ^ (Δ.K₀ V))
    (f : C₀.F) (hf : f ∈ V.1) : c * Δ.dr f ∈ V.1 := by
  obtain ⟨τ, hτ⟩ := (PadicSections.V.CBaseT_base Ω C₀.F hFF).2.1 V
  rw [← V.1.valuation_le_one_iff, map_mul]
  have hne := unif_ne' V τ hτ
  calc V.1.valuation c * V.1.valuation (Δ.dr f)
      ≤ V.1.valuation τ ^ (Δ.K₀ V) * V.1.valuation (Δ.dr τ) := mul_le_mul' (hc τ hτ) (hdb V τ hτ f hf)
    _ = 1 := by rw [Δ.hK V τ hτ, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]

theorem deg_nInf [IsAlgClosed Ω] (C₀ : Cv K Ω) (hFF : IsFunField Ω C₀.F) (N : ℤ) :
    (C₀.nInf N).deg = N := by
  have : C₀.nInf N = Finsupp.single C₀.inf N := by
    rw [Cv.nInf, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, divisor_deg_single₈, (PadicSections.V.CBaseT_base Ω C₀.F hFF).2.2.2.2.2.1]
  simp

theorem inRiemannRochSpace_mono {F : Type} [Field F] [Algebra Ω F] {D D' : HDiv Ω F} (h : D ≤ D') {f : F}
    (hf : InL D f) : InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ?_
  have hne := unif_ne' V t ht
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hne) ht.1.le (by have := h V; omega)

theorem unit_val {F : Type} [Field F] [Algebra Ω F] (V : HPlace Ω F) (c : Ω) (hc : c ≠ 0) :
    V.1.valuation (algebraMap Ω F c) = 1 := by
  have h1 : algebraMap Ω F c ∈ V.1 := V.2.1 c
  have h2 : (algebraMap Ω F c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have a1 := (V.1.valuation_le_one_iff _).2 h1
  have a2 := (V.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at a2
  have hne : V.1.valuation (algebraMap Ω F c) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]; exact hc
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

end PadicSections.G.RiemannRochMonotoneConstantValuation
