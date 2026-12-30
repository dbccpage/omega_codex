import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.LineIntegrability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff
noncomputable section
namespace ArtinGalois.SelectionFamilyTruncation
open ArtinGalois.AW ArtinGalois.A9 ArtinGaloisProofs.WeightFactorizationLines

theorem selectN_holds : SelectN := by
  intro H r h ζ η cυ cα cz N _ cf ν a m hr hζ hζc hT hcz hcα hsum
  obtain ⟨i1, s1⟩ := verticalLine_inversion_smooth hζ hζc cυ
  obtain ⟨i3, s3⟩ := integral_kk_mul_exp_vertical_line hcα
  have t2 := fun k => verticalLine_inversion_testFunction hr (hT k) (hcz k).1 (hcz k).2
  let f1 : N → ℝ → ℂ := fun n s => hat ζ ((cυ : ℂ) + s * I) * exp (-((ν n : ℂ) * ((cυ : ℂ) + s * I)))
  let f2 : N → Fin h → ℝ → ℂ := fun n k s => hat (η k) ((cz k : ℂ) + s * I) * exp (-((m n k : ℂ) * ((cz k : ℂ) + s * I)))
  let f3 : N → ℝ → ℂ := fun n s => kk ((cα : ℂ) + s * I) * exp (-((a n : ℂ) * ((cα : ℂ) + s * I)))
  let F : N → LineParameters h → ℂ := fun n t => cf n * (f1 n t.1 * (∏ k, f2 n k (t.2.1 k)) * f3 n t.2.2)
  have l1 := fun n => line_exp i1 (ν n) cυ
  have l2 := fun n k => line_exp (t2 k).1 (m n k) (cz k)
  have l3 := fun n => line_exp i3 (a n) cα
  have hint : ∀ n, Integrable (F n) := fun n =>
    (sep_integrable (l1 n).1 (fun k => (l2 n k).1) (l3 n).1).const_mul (cf n)
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖cf n‖ * Real.exp (-(ν n * cυ) - ∑ k, m n k * cz k - a n * cα) *
      ((∫ s : ℝ, ‖hat ζ ((cυ : ℂ) + s * I)‖) * (∏ k, ∫ s : ℝ, ‖hat (η k) ((cz k : ℂ) + s * I)‖) *
        ∫ s : ℝ, ‖kk ((cα : ℂ) + s * I)‖) := fun n => by
    have e : ∀ t : LineParameters h, ‖F n t‖ = ‖cf n‖ * (‖f1 n t.1‖ * (∏ k, ‖f2 n k (t.2.1 k)‖) * ‖f3 n t.2.2‖) := fun t => by
      show ‖cf n * (f1 n t.1 * (∏ k, f2 n k (t.2.1 k)) * f3 n t.2.2)‖ = _
      rw [norm_mul, norm_mul, norm_mul, norm_prod]
    simp_rw [e]
    rw [integral_const_mul, sep_int (fun s => ‖f1 n s‖) (fun k s => ‖f2 n k s‖) (fun s => ‖f3 n s‖), (l1 n).2, (l3 n).2]
    have q2 : ∀ k, ∫ s, ‖f2 n k s‖ = Real.exp (-(m n k * cz k)) * ∫ s : ℝ, ‖hat (η k) ((cz k : ℂ) + s * I)‖ :=
      fun k => (l2 n k).2
    rw [Finset.prod_congr rfl fun k _ => q2 k]
    rw [Finset.prod_mul_distrib, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    ring
  have hsi : Summable fun n => ∫ t, ‖F n t‖ := by
    simp_rw [hnorm]
    exact hsum.mul_right _
  have hpt : ∀ t : LineParameters h, hat ζ ((cυ : ℂ) + t.1 * I) * (∏ k, hat (η k) ((cz k : ℂ) + t.2.1 k * I)) *
      kk ((cα : ℂ) + t.2.2 * I) * ∑' n, cf n * exp (-((ν n : ℂ) * ((cυ : ℂ) + t.1 * I)) -
        ∑ k, (m n k : ℂ) * ((cz k : ℂ) + t.2.1 k * I) - (a n : ℂ) * ((cα : ℂ) + t.2.2 * I)) = ∑' n, F n t := fun t => by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have ee : exp (-((ν n : ℂ) * ((cυ : ℂ) + t.1 * I)) - ∑ k, (m n k : ℂ) * ((cz k : ℂ) + t.2.1 k * I) -
        (a n : ℂ) * ((cα : ℂ) + t.2.2 * I)) = exp (-((ν n : ℂ) * ((cυ : ℂ) + t.1 * I))) *
        (∏ k, exp (-((m n k : ℂ) * ((cz k : ℂ) + t.2.1 k * I)))) * exp (-((a n : ℂ) * ((cα : ℂ) + t.2.2 * I))) := by
      rw [← Complex.exp_sum, ← exp_add, ← exp_add, Finset.sum_neg_distrib]
      ring_nf
    rw [ee]
    show _ = cf n * ((hat ζ ((cυ : ℂ) + t.1 * I) * exp (-((ν n : ℂ) * ((cυ : ℂ) + t.1 * I)))) *
      (∏ k, hat (η k) ((cz k : ℂ) + t.2.1 k * I) * exp (-((m n k : ℂ) * ((cz k : ℂ) + t.2.1 k * I)))) *
      (kk ((cα : ℂ) + t.2.2 * I) * exp (-((a n : ℂ) * ((cα : ℂ) + t.2.2 * I)))))
    rw [Finset.prod_mul_distrib]
    ring
  have hval : ∀ n, ∫ t, F n t = (2 * Real.pi : ℂ) ^ (h + 2) * (cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ)) :=
    fun n => by
      simp only [F]
      rw [integral_const_mul, sep_int, s1, s3]
      have q2 : ∀ k, ∫ s, f2 n k s = 2 * Real.pi * η k (m n k) := fun k => (t2 k).2 (m n k)
      rw [Finset.prod_congr rfl fun k _ => q2 k]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
  calc _ = ∫ t, ∑' n, F n t := integral_congr_ae (ae_of_all _ hpt)
    _ = ∑' n, ∫ t, F n t := (integral_tsum_of_summable_integral_norm hint hsi).symm
    _ = _ := by simp_rw [hval]; rw [tsum_mul_left]

end ArtinGalois.SelectionFamilyTruncation
