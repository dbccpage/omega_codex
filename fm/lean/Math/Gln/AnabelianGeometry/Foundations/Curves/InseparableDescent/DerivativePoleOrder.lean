import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.ConstantValuation

noncomputable section

open Classical

namespace PadicSections.G.DerivativePoleValuation

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.UniformizerExactValuation PadicSections.G.LeibnizPoleValuation PadicSections.G.RiemannRochMonotoneConstantValuation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem leibnizOn_coordinateDerivation (C₀ : Cv K Ω) (Δ : CoordinateDerivation₂ C₀) : LeibOn (⊤ : Subfield C₀.F) (fun f => Δ.dr f) := by
  intro a _ b _
  refine ⟨map_add _ _ _, ?_⟩
  simp only [Derivation.leibniz, smul_eq_mul]

theorem valuation_deriv_of_pole (C₀ : Cv K Ω) (Δ : CoordinateDerivation₂ C₀)
    (hdb : ∀ (V : C₀.CurvePlace₂) (τ : C₀.F), IsUnif V τ → ∀ f ∈ V.1,
      V.1.valuation (Δ.dr f) ≤ V.1.valuation (Δ.dr τ))
    (V : C₀.CurvePlace₂) (t : C₀.F) (ht : IsUnif V t) (s : C₀.F) (N : ℕ) (hN : ((N + 1 : ℕ) : Ω) ≠ 0)
    (hs : V.1.valuation s = ((V.1.valuation t)⁻¹) ^ (N + 1)) :
    V.1.valuation (Δ.dr s) = ((V.1.valuation t)⁻¹) ^ (N + 2) * V.1.valuation (Δ.dr t) := by
  have hne := unif_ne' V t ht
  have ht0 : t ≠ 0 := fun h => hne (by rw [h, map_zero])
  have hpos : 0 < V.1.valuation t := zero_lt_iff.2 hne
  set γ := V.1.valuation t with hγ
  have hdt0 : V.1.valuation (Δ.dr t) ≠ 0 := by
    rw [Δ.hK V t ht]; exact zpow_ne_zero _ hne
  set g := s * t ^ (N + 1) with hg
  have hgv : V.1.valuation g = 1 := by
    rw [hg, map_mul, map_pow, hs, ← hγ, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hne)]
  have hsg : s = g * (t⁻¹) ^ (N + 1) := by
    rw [hg, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
  have hL := leibnizOn_coordinateDerivation C₀ Δ
  have hd : Δ.dr s = g * (((N + 1 : ℕ) : C₀.F) * (t⁻¹) ^ N * (-(t⁻¹ ^ 2) * Δ.dr t)) +
      (t⁻¹) ^ (N + 1) * Δ.dr g := by
    rw [hsg]
    have h1 := (hL g trivial ((t⁻¹) ^ (N + 1)) trivial).2
    have h2 := lb_pow hL (a := t⁻¹) trivial N
    have h3 := lb_inv hL (a := t) trivial ht0
    simp only at h1 h2 h3
    rw [h1, h2, h3]
  have hNv : V.1.valuation (((N + 1 : ℕ) : C₀.F)) = 1 := by
    rw [← map_natCast (algebraMap Ω C₀.F)]; exact unit_val V _ hN
  have hgV : g ∈ V.1 := (V.1.valuation_le_one_iff _).1 hgv.le
  have hX : V.1.valuation (g * (((N + 1 : ℕ) : C₀.F) * (t⁻¹) ^ N * (-(t⁻¹ ^ 2) * Δ.dr t))) =
      (γ⁻¹) ^ (N + 2) * V.1.valuation (Δ.dr t) := by
    simp only [map_mul, Valuation.map_neg, map_pow, map_inv₀, hgv, hNv, one_mul, ← hγ]
    rw [← mul_assoc, ← pow_add]
  have hY : V.1.valuation ((t⁻¹) ^ (N + 1) * Δ.dr g) < (γ⁻¹) ^ (N + 2) * V.1.valuation (Δ.dr t) := by
    rw [map_mul, map_pow, map_inv₀, ← hγ]
    have hlt : (γ⁻¹) ^ (N + 1) < (γ⁻¹) ^ (N + 2) := by
      rw [pow_succ (γ⁻¹) (N + 1)]
      exact lt_mul_of_one_lt_right (pow_pos (inv_pos.2 hpos) _) (one_lt_inv₀ hpos |>.2 ht.1)
    calc (γ⁻¹) ^ (N + 1) * V.1.valuation (Δ.dr g)
        ≤ (γ⁻¹) ^ (N + 1) * V.1.valuation (Δ.dr t) := by gcongr; exact hdb V t ht g hgV
      _ < (γ⁻¹) ^ (N + 2) * V.1.valuation (Δ.dr t) :=
          mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hdt0)
  rw [hd, Valuation.map_add_eq_of_lt_left _ (hX ▸ hY), hX]

end PadicSections.G.DerivativePoleValuation
