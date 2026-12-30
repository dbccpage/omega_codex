import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochUpperBound

noncomputable section

open Classical

namespace PadicSections.G.UniformizerExactValuation

open PadicSections.B

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem unif_ne' (V : HPlace kb F) (t : F) (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
    by_contra h; push Not at h; exact V.2.2 (eq_top_iff.mpr (fun a _ => h a))
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ V.1.zero_mem)
  have hv : ¬ V.1.valuation a ≤ 1 := fun h => ha ((V.1.valuation_le_one_iff a).mp h)
  have hv' : 1 < V.1.valuation a := lt_of_not_ge hv
  have hva : V.1.valuation a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha0
  have hinv : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv'
  have hle := ht.2 a⁻¹ hinv
  intro h0
  rw [h0, le_zero_iff, map_inv₀, inv_eq_zero] at hle
  exact hva hle

theorem unif_val_eq {V : HPlace kb F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t' = V.1.valuation t := le_antisymm (ht.2 _ ht'.1) (ht'.2 _ ht.1)

variable [IsAlgClosed kb]

theorem riemannRoch_of_large_degree₂ (hF : IsFunField kb F) (g : ℕ) (hg : IsGenus kb F g) (D : HDiv kb F)
    (hD : 2 * (g : ℤ) - 2 < D.deg) : (Module.finrank kb (LSp D) : ℤ) = D.deg + 1 - g := by
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_by_repartitions kb F hF g hg
  have hb := PadicSections.V.CBaseT_base kb F hF
  have h0 := hK 0
  have hKK := hK K
  rw [sub_zero, hb.2.2.2.1] at h0
  rw [sub_self, hb.2.2.2.1] at hKK
  have hd0 : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  rw [hd0] at h0
  have hKdeg : K.deg = 2 * (g : ℤ) - 2 := by push_cast at h0 hKK ⊢; linarith
  have hneg : (K - D).deg < 0 := by rw [RiemannRochInterpolation.deg_sub, hKdeg]; linarith
  have hbot := PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF (K - D) hneg
  have := hK D
  rw [hbot, finrank_bot] at this
  simpa using this

theorem exists_drop (hF : IsFunField kb F) (g : ℕ) (hg : IsGenus kb F g) (D : HDiv kb F)
    (V : HPlace kb F) (hD : 2 * (g : ℤ) - 2 < D.deg - 1) :
    ∃ s ∈ LSp D, s ∉ LSp (D - Finsupp.single V 1) := by
  have hb := PadicSections.V.CBaseT_base kb F hF
  have hdeg : (D - Finsupp.single V 1).deg = D.deg - 1 := by
    rw [RiemannRochInterpolation.deg_sub, divisor_deg_single₈, hb.2.2.2.2.2.1 V]; simp
  have h1 := riemannRoch_of_large_degree₂ hF g hg D (by linarith)
  have h2 := riemannRoch_of_large_degree₂ hF g hg (D - Finsupp.single V 1) (by rw [hdeg]; exact hD)
  rw [hdeg] at h2
  by_contra hne
  push Not at hne
  have hle : LSp D ≤ LSp (D - Finsupp.single V 1) := fun s hs => hne s hs
  have := (hg.1 (D - Finsupp.single V 1)).1
  have hfin := Submodule.finrank_mono hle
  omega

omit [IsAlgClosed kb] in
theorem exact_val (D : HDiv kb F) (V : HPlace kb F) (s : F) (hs : s ∈ LSp D)
    (hs' : s ∉ LSp (D - Finsupp.single V 1)) (τ : F) (hτ : IsUnif V τ) :
    V.1.valuation s = V.1.valuation τ ^ (-(D V)) := by
  rw [mem_riemannRochSpace_iff_inL₃] at hs hs'
  have hle := hs V τ hτ
  have hne : V.1.valuation τ ≠ 0 := unif_ne' V τ hτ
  by_contra hneq
  apply hs'
  intro W t ht
  by_cases hW : W = V
  · rw [hW] at ht ⊢
    rw [unif_val_eq hτ ht, Finsupp.sub_apply, Finsupp.single_eq_same]
    have hlt : V.1.valuation s < V.1.valuation τ ^ (-(D V)) := lt_of_le_of_ne hle hneq
    set x := s * τ ^ (D V) with hx
    have hxv : V.1.valuation x < 1 := by
      rw [hx, map_mul, map_zpow₀]
      calc V.1.valuation s * V.1.valuation τ ^ (D V)
          < V.1.valuation τ ^ (-(D V)) * V.1.valuation τ ^ (D V) :=
            mul_lt_mul_of_pos_right hlt (zpow_pos (zero_lt_iff.2 hne) _)
        _ = 1 := by rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
    have hx2 := hτ.2 x hxv
    rw [hx, map_mul, map_zpow₀] at hx2
    have : V.1.valuation s ≤ V.1.valuation τ * V.1.valuation τ ^ (-(D V)) := by
      calc V.1.valuation s = V.1.valuation s * V.1.valuation τ ^ (D V) * V.1.valuation τ ^ (-(D V)) := by
            rw [mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, mul_one]
        _ ≤ V.1.valuation τ * V.1.valuation τ ^ (-(D V)) :=
            mul_le_mul_of_nonneg_right hx2 zero_le
    calc V.1.valuation s ≤ V.1.valuation τ * V.1.valuation τ ^ (-(D V)) := this
      _ = V.1.valuation τ ^ (-(D V - 1)) := by
        rw [show -(D V - 1) = 1 + -(D V) by ring, zpow_add₀ hne, zpow_one]
  · have := hs W t ht
    rwa [Finsupp.sub_apply, Finsupp.single_eq_of_ne hW, sub_zero]

end PadicSections.G.UniformizerExactValuation
