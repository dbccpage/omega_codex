import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.PairFactorMajorant
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.GaussianDecay
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq)

lemma prod_pairs {α : Type*} [Fintype α] [LinearOrder α] (q : α) (F : α → α → ℂ) (Fq : α → ℝ) (Co : ℝ)
    (hCo : 1 ≤ Co) (hFq : ∀ a, 0 ≤ Fq a)
    (h1 : ∀ a b, a < b → a ≠ q → b ≠ q → ‖F a b‖ ≤ Co)
    (h2 : ∀ b, q < b → ‖F q b‖ ≤ Fq b) (h3 : ∀ a, a < q → ‖F a q‖ ≤ Fq a) :
    ‖∏ a, ∏ b, (if a < b then F a b else 1)‖ ≤
      Co ^ (Fintype.card α * Fintype.card α) * ∏ a ∈ Finset.univ.erase q, Fq a := by
  set H1 : α → α → ℝ := fun a b => if a < b ∧ a ≠ q ∧ b ≠ q then Co else 1
  set H2 : α → α → ℝ := fun a b => if a = q ∧ q < b then Fq b else 1
  set H3 : α → α → ℝ := fun a b => if b = q ∧ a < q then Fq a else 1
  have hle : ∀ a b, ‖(if a < b then F a b else 1)‖ ≤ H1 a b * H2 a b * H3 a b := by
    intro a b
    simp only [H1, H2, H3]
    by_cases hab : a < b
    · rw [if_pos hab]
      by_cases ha : a = q
      · subst ha
        have hb : b ≠ a := (ne_of_lt hab).symm
        simp [hab, hb, h2 b hab]
      · by_cases hb : b = q
        · subst hb
          have : ¬ b < a := not_lt.2 hab.le
          simp [ha, hab, h3 a hab, this]
        · simp [hab, ha, hb, h1 a b hab ha hb]
    · rw [if_neg hab]
      have : ¬ (a = q ∧ q < b) := fun h => hab (h.1 ▸ h.2)
      have h' : ¬ (b = q ∧ a < q) := fun h => hab (h.1 ▸ h.2)
      simp [hab, this, h']
  have hH1 : ∀ a b, 0 ≤ H1 a b := fun a b => by simp only [H1]; split_ifs <;> linarith
  have hH2 : ∀ a b, 0 ≤ H2 a b := fun a b => by simp only [H2]; split_ifs <;> simp [hFq]
  have hH3 : ∀ a b, 0 ≤ H3 a b := fun a b => by simp only [H3]; split_ifs <;> simp [hFq]
  calc ‖∏ a, ∏ b, (if a < b then F a b else 1)‖ = ∏ a, ∏ b, ‖(if a < b then F a b else 1)‖ := by
        simp only [norm_prod]
    _ ≤ ∏ a, ∏ b, (H1 a b * H2 a b * H3 a b) :=
        Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun b _ => norm_nonneg _)
          fun a _ => Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hle a b
    _ = (∏ a, ∏ b, H1 a b) * ((∏ a, ∏ b, H2 a b) * (∏ a, ∏ b, H3 a b)) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ ≤ Co ^ (Fintype.card α * Fintype.card α) * ∏ a ∈ Finset.univ.erase q, Fq a := by
        have e1 : ∏ a, ∏ b, H1 a b ≤ Co ^ (Fintype.card α * Fintype.card α) := by
          calc ∏ a, ∏ b, H1 a b ≤ ∏ _a : α, ∏ _b : α, Co :=
                Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun b _ => hH1 a b)
                  fun a _ => Finset.prod_le_prod₀ (fun b _ => hH1 a b) fun b _ => by
                    simp only [H1]; split_ifs <;> linarith
            _ = _ := by simp [Finset.prod_const, ← pow_mul]
        have e2 : ∏ a, ∏ b, H2 a b = ∏ b, (if q < b then Fq b else 1) := by
          rw [Finset.prod_eq_single q]
          · simp [H2]
          · intro a _ ha; simp [H2, ha]
          · simp
        have e3 : ∏ a, ∏ b, H3 a b = ∏ a, (if a < q then Fq a else 1) := by
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Finset.prod_eq_single q]
          · simp [H3]
          · intro b _ hb; simp [H3, hb]
          · simp
        have e4 : (∏ b, (if q < b then Fq b else 1)) * ∏ a, (if a < q then Fq a else 1) =
            ∏ a ∈ Finset.univ.erase q, Fq a := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
          simp only [lt_irrefl, if_false, mul_one]
          refine Finset.prod_congr rfl fun a ha => ?_
          have hne := Finset.ne_of_mem_erase ha
          rcases lt_or_gt_of_ne hne with h | h
          · simp [h, not_lt.2 h.le]
          · simp [h, not_lt.2 h.le]
        rw [e2, e3, e4]
        exact mul_le_mul_of_nonneg_right e1 (Finset.prod_nonneg fun a _ => hFq a)


lemma Fa_le_mul_rpow {Q θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (Q1 : 1 ≤ Q) {B : Base} (β' : B.Form) (z : ℂ) (κ : Kind B)
    (u : ℂ) (hr1 : (u - conj z).re ≠ 0) (hr2 : (u + z).re ≠ 0) (hi : (u + z).im ≠ 0) :
    MovedPairFactorBound Q β' z κ u ≤ 2 * Q ^ 12 * (1 + |(u - conj z).re| ^ (-θ) + |(u + z).re| ^ (-θ)) *
      (1 + |(u + z).im| ^ (-(1 - θ))) := by
  have Q0 : 0 < Q := by linarith
  set A1 := |(u - conj z).re| ^ (-θ)
  set A2 := |(u + z).re| ^ (-θ)
  set Bt := |(u + z).im| ^ (-(1 - θ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hB : 0 ≤ Bt := by positivity
  have him : (u - conj z).im = (u + z).im := by simp
  have i1 : (min 1 ‖u - conj z‖)⁻¹ ≤ 1 + A1 * Bt := by
    have := inv_min_le h0 h1 (u - conj z) hr1 (by rw [him]; exact hi)
    rwa [him] at this
  have i2 : (min 1 ‖u + z‖)⁻¹ ≤ 1 + A2 * Bt := inv_min_le h0 h1 (u + z) hr2 hi
  unfold MovedPairFactorBound
  split_ifs
  · calc Q ^ 11 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) ≤ Q ^ 11 * (2 * ((1 + A1 + A2) * (1 + Bt))) := by
          gcongr; nlinarith
      _ ≤ Q ^ 12 * (2 * ((1 + A1 + A2) * (1 + Bt))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Q1 (by norm_num)) (by positivity)
      _ = _ := by ring
  · have : 1 ≤ (1 + A1 + A2) * (1 + Bt) := by nlinarith
    nlinarith [pow_pos Q0 12]

end ArtinGaloisProofs.HorizontalEndsEstimate
