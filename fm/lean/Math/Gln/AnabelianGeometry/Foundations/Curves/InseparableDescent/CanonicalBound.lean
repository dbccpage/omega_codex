import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.DerivativePoleOrder

noncomputable section

open Classical

namespace PadicSections.G.CanonicalDivisorBound

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G PadicSections.G.UniformizerExactValuation PadicSections.G.LeibnizPoleValuation PadicSections.G.RiemannRochMonotoneConstantValuation PadicSections.G.DerivativePoleValuation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem nInf_apply (C₀ : Cv K Ω) (N : ℤ) (W : C₀.CurvePlace₂) :
    C₀.nInf N W = if W = C₀.inf then N else 0 := by
  simp only [Cv.nInf, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : W = C₀.inf
  · simp [h]
  · simp [h, Ne.symm h]

theorem hbound [IsAlgClosed Ω] (C₀ : Cv K Ω) (hFF : IsFunField Ω C₀.F)
    (hgen : IsGenus Ω C₀.F C₀.g) (Δ : CoordinateDerivation₂ C₀)
    (hdb : ∀ (V : C₀.CurvePlace₂) (τ : C₀.F), IsUnif V τ → ∀ f ∈ V.1,
      V.1.valuation (Δ.dr f) ≤ V.1.valuation (Δ.dr τ))
    (N' : ℕ) (hNΩ : ((N' + 1 : ℕ) : Ω) ≠ 0) (hNg : 2 * (C₀.g : ℤ) + 3 ≤ (N' + 1 : ℕ))
    (c : C₀.F) (h : ∀ f ∈ LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)),
      c * Δ.dr f ∈ LSp (C₀.nInf ((N' + 2 : ℕ) : ℤ)))
    (V : C₀.CurvePlace₂) (τ : C₀.F) (hτ : IsUnif V τ) :
    V.1.valuation c ≤ V.1.valuation τ ^ (Δ.K₀ V) := by
  have hne := unif_ne' V τ hτ
  have hb := PadicSections.V.CBaseT_base Ω C₀.F hFF
  have hfinal : ∀ X : (V.1.ValueGroup), V.1.valuation c * (X * V.1.valuation τ ^ (-Δ.K₀ V)) ≤ X →
      X ≠ 0 → V.1.valuation c ≤ V.1.valuation τ ^ (Δ.K₀ V) := by
    intro X hX hX0
    have h1 : V.1.valuation c * V.1.valuation τ ^ (-Δ.K₀ V) ≤ 1 := by
      have := mul_le_mul_left hX X⁻¹
      rwa [mul_comm X, ← mul_assoc, mul_assoc _ X X⁻¹, mul_inv_cancel₀ hX0, mul_one] at this
    calc V.1.valuation c = V.1.valuation c * V.1.valuation τ ^ (-Δ.K₀ V) * V.1.valuation τ ^ (Δ.K₀ V) := by
          rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]
      _ ≤ 1 * V.1.valuation τ ^ (Δ.K₀ V) := mul_le_mul_left h1 _
      _ = _ := one_mul _
  by_cases hV : V = C₀.inf
  · subst hV
    obtain ⟨s', hs'1, hs'2⟩ := exists_drop hFF C₀.g hgen (C₀.nInf ((N' + 1 : ℕ) : ℤ)) C₀.inf
      (by rw [deg_nInf C₀ hFF]; push_cast at hNg ⊢; linarith)
    have hval := exact_val _ _ s' hs'1 hs'2 τ hτ
    rw [nInf_apply, if_pos rfl] at hval
    have hval' : C₀.inf.1.valuation s' = ((C₀.inf.1.valuation τ)⁻¹) ^ (N' + 1) := by
      rw [hval, zpow_neg, zpow_natCast, inv_pow]
    have hd := valuation_deriv_of_pole C₀ Δ hdb C₀.inf τ hτ s' N' hNΩ hval'
    have hm := (mem_riemannRochSpace_iff_inL₃.1 (h s' hs'1)) C₀.inf τ hτ
    rw [nInf_apply, if_pos rfl, map_mul, hd, Δ.hK _ τ hτ] at hm
    refine hfinal (((C₀.inf.1.valuation τ)⁻¹) ^ (N' + 2)) ?_ (pow_ne_zero _ (inv_ne_zero hne))
    have hz : C₀.inf.1.valuation τ ^ (-(((N' + 2 : ℕ) : ℤ))) = ((C₀.inf.1.valuation τ)⁻¹) ^ (N' + 2) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hz] at hm
    exact hm
  · set D' := C₀.nInf ((N' + 1 : ℕ) : ℤ) - Finsupp.single V 1 with hD'
    have hdeg : D'.deg = ((N' + 1 : ℕ) : ℤ) - 1 := by
      rw [hD', RiemannRochInterpolation.deg_sub, deg_nInf C₀ hFF, divisor_deg_single₈, hb.2.2.2.2.2.1 V]; simp
    obtain ⟨s', hs'1, hs'2⟩ := exists_drop hFF C₀.g hgen D' V
      (by rw [hdeg]; push_cast at hNg ⊢; linarith)
    have hval := exact_val _ _ s' hs'1 hs'2 τ hτ
    rw [hD', Finsupp.sub_apply, nInf_apply, if_neg hV, Finsupp.single_eq_same] at hval
    norm_num at hval
    have hs'u : IsUnif V s' := ⟨by rw [hval]; exact hτ.1, fun a ha => by rw [hval]; exact hτ.2 a ha⟩
    have hs'L : s' ∈ LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)) := by
      rw [mem_riemannRochSpace_iff_inL₃] at hs'1 ⊢
      refine inRiemannRochSpace_mono ?_ hs'1
      intro W
      simp only [hD', Finsupp.coe_sub, Pi.sub_apply]
      have : (0 : ℤ) ≤ (Finsupp.single V (1 : ℤ)) W := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      omega
    have hm := (mem_riemannRochSpace_iff_inL₃.1 (h s' hs'L)) V τ hτ
    rw [nInf_apply, if_neg hV, neg_zero, zpow_zero, map_mul, Δ.hK V s' hs'u, hval] at hm
    exact hfinal 1 (by rw [one_mul]; exact hm) one_ne_zero

end PadicSections.G.CanonicalDivisorBound
