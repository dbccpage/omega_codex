import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.DimensionOnClasses

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isDivOf_algebraMap_zero₇ {c : ka} (hc : c ≠ 0) : B.IsDivOf ka K (algebraMap ka K c) 0 := by
  intro V t _
  rw [valuation_algebraMap_const_eq_one₁₂ V hc, Finsupp.coe_zero, Pi.zero_apply, zpow_zero]

theorem mem_prin_of_isDivOf {a : K} (ha : a ≠ 0) {D : B.HDiv ka K} (h : B.IsDivOf ka K a D) :
    D ∈ B.Prin ka K := ⟨a, ha, h⟩

theorem ncard_effective_linearly_equivalent_mul_add_one [Finite ka] (hbase : FunctionFieldBasicProperties ka K) (D : B.HDiv ka K) :
    {E : B.HDiv ka K | 0 ≤ E ∧ E - D ∈ B.Prin ka K}.ncard * (Nat.card ka - 1) + 1 =
      Nat.card ka ^ Module.finrank ka (B.LSp D) := by
  have hu := hbase.1
  have hfd := hbase.2.1 D
  have hd := hbase.2.2.2.2.1
  have h1 := hbase.2.2.2.1
  have : Fintype ka := Fintype.ofFinite ka
  set L' := (riemannRochFinset D).erase 0 with hL'
  have hmem : ∀ a, a ∈ L' ↔ a ≠ 0 ∧ a ∈ B.LSp D := by
    intro a; rw [hL', Finset.mem_erase, mem_riemannRochFinset hfd]
  have hcardL : L'.card + 1 = Nat.card ka ^ Module.finrank ka (B.LSp D) := by
    rw [hL', Finset.card_erase_add_one ((mem_riemannRochFinset hfd 0).2 (Submodule.zero_mem _)),
      card_riemannRochFinset hfd]
  set φ : K → B.HDiv ka K := fun a => chosenDivisor (ka := ka) a + D with hφ
  set T := L'.image φ with hT
  have hTset : (T : Set (B.HDiv ka K)) = {E : B.HDiv ka K | 0 ≤ E ∧ E - D ∈ B.Prin ka K} := by
    ext E
    simp only [hT, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha0, haL⟩ := (hmem a).1 ha
      have hda := isDivOf_chosenDivisor hd ha0
      refine ⟨?_, ?_⟩
      · exact (inL_iff_nonneg_add hu hda D).1 ((mem_riemannRochSpace_iff_inL₄ D a).1 haL)
      · simp only [hφ, add_sub_cancel_right]; exact mem_prin_of_isDivOf ha0 hda
    · rintro ⟨h0, ⟨f, hf, hfE⟩⟩
      refine ⟨f, (hmem f).2 ⟨hf, ?_⟩, ?_⟩
      · rw [mem_riemannRochSpace_iff_inL₄, inL_iff_nonneg_add hu hfE D, sub_add_cancel]; exact h0
      · simp only [hφ]
        rw [isDivOf_unique_of_exists_unif₂ hu (isDivOf_chosenDivisor hd hf) hfE, sub_add_cancel]
  have exists_place_above₆ : ∀ E ∈ T, (L'.filter fun a => φ a = E).card = Nat.card ka - 1 := by
    intro E hE
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨ha00, ha0L⟩ := (hmem a0).1 ha0
    have hda0 := isDivOf_chosenDivisor hd ha00
    have heq : (L'.filter fun a => φ a = φ a0) =
        Finset.image (fun c : kaˣ => algebraMap ka K (c : ka) * a0) Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hbe⟩
        obtain ⟨hb0, -⟩ := (hmem b).1 hb
        have hdb := isDivOf_chosenDivisor hd hb0
        have hdd : chosenDivisor (ka := ka) b = chosenDivisor (ka := ka) a0 := by
          simpa [hφ] using hbe
        have hq : B.IsDivOf ka K (b * a0⁻¹) 0 := by
          have := isDivOf_mul₁₀ hdb (isDivOf_inv₁₁ hda0)
          rwa [hdd, add_neg_cancel] at this
        have hqL : b * a0⁻¹ ∈ B.LSp (0 : B.HDiv ka K) := by
          rw [mem_riemannRochSpace_iff_inL₄, inL_iff_nonneg_add hu hq, add_zero]
        obtain ⟨c, hc⟩ := L0_const h1 hqL
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero] at hc
          exact mul_ne_zero hb0 (inv_ne_zero ha00) hc.symm
        refine ⟨Units.mk0 c hc0, ?_⟩
        rw [Units.val_mk0, hc, mul_assoc, inv_mul_cancel₀ ha00, mul_one]
      · rintro ⟨c, rfl⟩
        have hc0 : (c : ka) ≠ 0 := c.ne_zero
        have hcK : algebraMap ka K (c : ka) ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (algebraMap ka K).injective]; exact hc0
        refine ⟨(hmem _).2 ⟨mul_ne_zero hcK ha00, ?_⟩, ?_⟩
        · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ ha0L
        · have := isDivOf_mul₁₀ (isDivOf_algebraMap_zero₇ (K := K) hc0) hda0
          rw [zero_add] at this
          simp only [hφ]
          rw [isDivOf_unique_of_exists_unif₂ hu (isDivOf_chosenDivisor hd (mul_ne_zero hcK ha00)) this]
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_units, Nat.card_eq_fintype_card]
    · intro c d hcd
      have := mul_right_cancel₀ ha00 hcd
      exact Units.ext ((algebraMap ka K).injective this)
  have hsum := Finset.card_eq_sum_card_image φ L'
  rw [Finset.sum_congr rfl exists_place_above₆, Finset.sum_const, smul_eq_mul] at hsum
  rw [← hTset, Set.ncard_coe_finset, ← hcardL, hsum]

end FunctionFieldLFunctionRoots
end G
end PadicSections
