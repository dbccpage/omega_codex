import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (IsPrincipalDivisorOf)
section RRA
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem valuation_ne_zero_of_isUnif₄ {V : HPlace K F} {t : F} (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra hc; push Not at hc; exact V.2.2 (eq_top_iff.2 fun x _ => hc x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have h1 : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < V.1.valuation a := by
      by_contra hc; push Not at hc; exact ha ((V.1.valuation_le_one_iff a).1 hc)
    exact inv_lt_one_of_one_lt₀ this
  have := ht.2 _ h1
  rw [h0, le_zero_iff, map_eq_zero] at this
  exact inv_ne_zero ha0 this
theorem valuation_zpow_le_zpow_iff_of_isUnif₂ {V : HPlace K F} {t : F} (ht : IsUnif V t) (a b : ℤ) :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a := by
  have h0 := valuation_ne_zero_of_isUnif₄ ht
  set u := Units.mk0 _ h0
  have hu : u < 1 := by rw [← Units.val_lt_val]; exact ht.1
  have e : ∀ n : ℤ, V.1.valuation t ^ n = ((u ^ n : _ˣ) : _) := fun n => by simp [u]
  rw [e, e, Units.val_le_val]
  have key : StrictAnti fun n : ℤ => u ^ n := strictAnti_int_of_succ_lt fun n => by
    rw [zpow_add_one]; exact mul_lt_of_lt_one_right' (u ^ n) hu
  exact key.le_iff_ge
theorem mem_riemannRochSpace_iff_nonneg (hu : ∀ V : HPlace K F, ∃ t, IsUnif V t) {D E : HDiv K F} {f : F} (hE : IsDivOf K F f E) :
    InL D f ↔ 0 ≤ E + D := by
  rw [Finsupp.le_def]
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    have := h V t ht
    rw [hE V t ht, valuation_zpow_le_zpow_iff_of_isUnif₂ ht] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]; omega
  · intro h V t ht
    rw [hE V t ht, valuation_zpow_le_zpow_iff_of_isUnif₂ ht]
    have := h V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this; omega
theorem divisor_deg_add₄ (D D' : HDiv K F) : (D + D').deg = D.deg + D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
theorem divisor_deg_neg₄ (D : HDiv K F) : (-D).deg = -D.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  simp [Finsupp.sum, Finset.sum_neg_distrib, neg_mul]
theorem divisor_deg_sub₄ (D D' : HDiv K F) : (D - D').deg = D.deg - D'.deg := by
  rw [sub_eq_add_neg, divisor_deg_add₄, divisor_deg_neg₄, ← sub_eq_add_neg]
theorem divisor_deg_single₃ (V : HPlace K F) (n : ℤ) : HDiv.deg (Finsupp.single V n : HDiv K F) = n * V.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (by simp)
theorem riemannRoch_exists_section_basePointFree [IsAlgClosed K] (hF : IsFunField K F) : ∃ g : ℕ,
    (∀ D : HDiv K F, (g : ℤ) ≤ D.deg → ∃ f E, IsPrincipalDivisorOf f E ∧ 0 ≤ E + D) ∧
    ∀ D : HDiv K F, 2 * (g : ℤ) ≤ D.deg → ∀ V, ∃ f E, IsPrincipalDivisorOf f E ∧ 0 ≤ E + D ∧ (E + D) V = 0 := by
  obtain ⟨⟨g, hg⟩, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  refine ⟨g, fun D hD => ?_, fun D hD V => ?_⟩
  · obtain ⟨hfd, hle⟩ := hg.1 D
    have hpos : 0 < Module.finrank K (LSp D) := by omega
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
    have hx0 : (x : F) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨E, hE⟩ := hdiv _ hx0
    exact ⟨x, E, ⟨hx0, hE⟩, (mem_riemannRochSpace_iff_nonneg hu hE).1 (mem_riemannRochSpace_iff_inL₃.1 x.2)⟩
  · set D' := D - Finsupp.single V 1
    have hdeg' : D'.deg = D.deg - 1 := by
      rw [divisor_deg_sub₄, divisor_deg_single₃, hdeg1 V]; simp
    have e1 := PadicSections.K.riemann_roch_large_degree K F hF g hg D (by omega)
    have e2 := PadicSections.K.riemann_roch_large_degree K F hF g hg D' (by omega)
    have hfd' := (hg.1 D').1
    have hnle : ¬ LSp D ≤ LSp D' := fun h => by
      have := Submodule.finrank_mono h; omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnle
    have hf0 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    obtain ⟨E, hE⟩ := hdiv f hf0
    have h1 := (mem_riemannRochSpace_iff_nonneg hu hE).1 (mem_riemannRochSpace_iff_inL₃.1 hf)
    have h2 : ¬ 0 ≤ E + D' := fun h => hf' (mem_riemannRochSpace_iff_inL₃.2 ((mem_riemannRochSpace_iff_nonneg hu hE).2 h))
    refine ⟨f, E, ⟨hf0, hE⟩, h1, ?_⟩
    rw [Finsupp.le_def] at h1 h2
    push Not at h2
    obtain ⟨W, hW⟩ := h2
    have hV := h1 V
    by_cases hWV : W = V
    · subst hWV
      simp only [D', Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same] at hW hV ⊢
      omega
    · have := h1 W
      simp only [D', Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_of_ne hWV, sub_zero] at hW this
      omega
end RRA
end PadicSections.G.LocalCurveModels
