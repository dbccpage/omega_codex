import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ShiftedSums

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem symplecticMatrix_mulVec_castAdd {R : Type} [CommRing R] (y : Fin (g + g) → R) (i : Fin g) :
    (StandardAlternatingMatrix₂ R g *ᵥ y) (Fin.castAdd g i) = y (Fin.natAdd g i) := by
  simp [StandardAlternatingMatrix₂, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, finSumFinEquiv_symm_addNat]

theorem symplecticMatrix_mulVec_natAdd {R : Type} [CommRing R] (y : Fin (g + g) → R) (i : Fin g) :
    (StandardAlternatingMatrix₂ R g *ᵥ y) (Fin.natAdd g i) = - y (Fin.castAdd g i) := by
  simp [StandardAlternatingMatrix₂, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, finSumFinEquiv_symm_addNat]

theorem sum_circleExp_div_mul_eq_zero_of_not_dvd {m : ℕ} (hm : m ≠ 0) (w : ℤ) (hw : ¬ (m : ℤ) ∣ w) :
    ∑ a : Fin m, ee (((a : ℕ) : ℝ) / m * w) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  set ζ := ee ((w : ℝ) / m) with hζdef
  have h1 : ∀ a : Fin m, ee (((a : ℕ) : ℝ) / m * w) = ζ ^ (a : ℕ) := by
    intro a; rw [hζdef, ← expTwoPiI_natCast_mul]; congr 1; ring
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) m]
  have hζ : ζ ≠ 1 := by
    intro h
    apply hw
    rw [hζdef] at h
    unfold ee at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h3 : ((((w : ℝ) / m : ℝ)) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hn]; ring
    have h4 : (w : ℝ) / m = n := by exact_mod_cast h3
    have h5 : (w : ℝ) = m * n := by field_simp at h4; linarith
    exact ⟨n, by exact_mod_cast h5⟩
  rw [geom_sum_eq hζ]
  have : ζ ^ m = 1 := by
    rw [hζdef, ← expTwoPiI_natCast_mul, show (m : ℝ) * ((w : ℝ) / m) = ((w : ℤ) : ℝ) by field_simp]
    exact expTwoPiI_intCast₂ w
  rw [this]; simp

theorem translation_conj_signedTranslation (b : Fin (g + g) → ℝ) (l : Fin (g + g) → ℤ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr (-b) (signedTranslation l (tr b F)) = ee (RealAlternatingForm b (zr l)) • signedTranslation l F := by
  unfold signedTranslation
  simp only [translate_smul₂, tr_tr, smul_smul]
  have h1 : -b + (zr l + b) = zr l := by abel
  rw [h1]
  congr 1
  have h2 : RealAlternatingForm (zr l + b) (-b) = RealAlternatingForm b (zr l) := by
    rw [symplecticForm_neg_right, symplecticForm_add_left₂, symplecticForm_self₄, symplecticForm_antisymm₃ (zr l) b]; ring
  rw [h2, show ee (RealAlternatingForm b (zr l)) = ee (RealAlternatingForm b (zr l) / 2) * ee (RealAlternatingForm b (zr l) / 2) by
    rw [← expTwoPiI_add₂]; congr 1; ring]
  ring

theorem sum_circleExp_symplecticForm_eq_ite {m : ℕ} (hm : m ≠ 0) (l : Fin (g + g) → Fin m) :
    ∑ t : Fin (g + g) → Fin m, ee (RealAlternatingForm (rr m (finVectorToInt t)) (zr (finVectorToInt l))) =
      if ∀ i, (l i : ℕ) = 0 then (m : ℂ) ^ (g + g) else 0 := by
  split_ifs with hl
  · have : finVectorToInt l = 0 := by funext i; simp [finVectorToInt, hl i]
    simp [this, intCastVector_zero, symplecticForm_zero_right, expTwoPiI_zero, Fintype.card_fun]
  · have hE : ∀ t : Fin (g + g) → Fin m, ee (RealAlternatingForm (rr m (finVectorToInt t)) (zr (finVectorToInt l))) =
        ∏ i, ee (((t i : ℕ) : ℝ) / m * (StandardAlternatingMatrix₂ ℝ g *ᵥ zr (finVectorToInt l)) i) := by
      intro t; rw [← expTwoPiI_sum]; congr 1
    simp_rw [hE]
    have hps := Fintype.prod_sum
      (fun (i : Fin (g + g)) (a : Fin m) => ee (((a : ℕ) : ℝ) / m * (StandardAlternatingMatrix₂ ℝ g *ᵥ zr (finVectorToInt l)) i))
    rw [← hps]
    push_neg at hl
    obtain ⟨j, hj⟩ := hl
    have hj0 : (0 : ℤ) < ((l j : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hjm : ((l j : ℕ) : ℤ) < m := by exact_mod_cast (l j).isLt
    have hnd : ¬ (m : ℤ) ∣ ((l j : ℕ) : ℤ) := fun h => by
      have := Int.le_of_dvd hj0 h; omega
    induction j using Fin.addCases with
    | left i =>
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd g i))
      have := sum_circleExp_div_mul_eq_zero_of_not_dvd hm (-((l (Fin.castAdd g i) : ℕ) : ℤ)) (by rwa [Int.dvd_neg])
      rw [← this]
      apply Finset.sum_congr rfl; intro a _
      rw [symplecticMatrix_mulVec_natAdd]; simp [zr, finVectorToInt]
    | right i =>
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd g i))
      have := sum_circleExp_div_mul_eq_zero_of_not_dvd hm (((l (Fin.natAdd g i) : ℕ) : ℤ)) hnd
      rw [← this]
      apply Finset.sum_congr rfl; intro a _
      rw [symplecticMatrix_mulVec_castAdd]; simp [zr, finVectorToInt]

theorem sum_translation_conj_sum_signedTranslation {m : ℕ} (hm : m ≠ 0) (F : (Fin (g + g) → ℝ) → ℂ) :
    ∑ t : Fin (g + g) → Fin m, tr (-rr m (finVectorToInt t))
      (∑ l : Fin (g + g) → Fin m, signedTranslation (finVectorToInt l) (tr (rr m (finVectorToInt t)) F)) =
        (m : ℂ) ^ (g + g) • F := by
  simp_rw [translate_sum, translation_conj_signedTranslation]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_circleExp_symplecticForm_eq_ite hm]
  let l0 : Fin (g + g) → Fin m := fun _ => ⟨0, Nat.pos_of_ne_zero hm⟩
  rw [Finset.sum_eq_single l0]
  · have : finVectorToInt l0 = 0 := by funext i; simp [finVectorToInt, l0]
    rw [if_pos (fun i => rfl), this, signedTranslation_zero]
  · intro l _ hl
    rw [if_neg, zero_smul]
    intro h; apply hl; funext i; exact Fin.ext (h i)
  · intro h; exact absurd (Finset.mem_univ _) h

end MumfordTateTateForms
