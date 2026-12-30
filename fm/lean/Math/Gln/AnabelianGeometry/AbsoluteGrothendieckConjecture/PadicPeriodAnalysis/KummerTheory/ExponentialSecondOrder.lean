import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscKummerHypothesis

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def linearFormSeries (lam : Fin S.g → Cp) : S.PS := ∑ j, MvPowerSeries.C (lam j) * MvPowerSeries.X j

lemma w_coeff_linForm (lam : Fin S.g → Cp) (I : Fin S.g →₀ ℕ) :
    MvPowerSeries.coeff I (linearFormSeries S lam) =
      ∑ j, lam j * (if I = Finsupp.single j 1 then 1 else 0) := by
  classical
  rw [linearFormSeries, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]

include S in
lemma w_factor_sq (x : ℝ) (hx : 0 ≤ x) (hr : x < expConvergenceRadius p) (n : ℕ) (hn : 2 ≤ n) :
    x ^ n / ‖(n.factorial : Cp)‖ ≤ x ^ 2 / expConvergenceRadius p := by
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hf := norm_factorial (w_padic S) (p := p) n
  rw [← expConvergenceRadius_defs_eq] at hf
  have hfpos : 0 < ‖(n.factorial : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hf
  rw [div_le_div_iff₀ hfpos hom]
  have h1 : x ^ k ≤ expConvergenceRadius p ^ k := pow_le_pow_left₀ hx hr.le k
  calc x ^ (k + 2) * expConvergenceRadius p = x ^ 2 * (x ^ k * expConvergenceRadius p) := by ring
    _ ≤ x ^ 2 * (expConvergenceRadius p ^ k * expConvergenceRadius p) := by gcongr
    _ = x ^ 2 * expConvergenceRadius p ^ (k + 1) := by ring
    _ ≤ x ^ 2 * ‖((k + 2).factorial : Cp)‖ := by gcongr

variable {S}

theorem w_exp_sub_lin (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p)
    (i0 : Fin S.g) (hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖) :
    S.gauss (S.expLin lam - 1 - linearFormSeries S lam) ≤
      (S.rad i0 * ‖lam i0‖) ^ 2 / expConvergenceRadius p := by
  classical
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  set Y := S.rad i0 * ‖lam i0‖ with hY
  have hY0 : 0 ≤ Y := mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _)
  have hY1 : Y ≤ 1 := (hlam i0).le.trans padicExpRadius_le_one
  have hB : 0 ≤ Y ^ 2 / expConvergenceRadius p := div_nonneg (sq_nonneg _) hom.le
  have hr0 : ∀ j, 0 ≤ S.rad j * ‖lam j‖ := fun j =>
    mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)
  apply w_gauss_le
  intro I
  unfold gaussWeightTerm
  rw [map_sub, map_sub, w_coeff_linForm, MvPowerSeries.coeff_one]
  by_cases h0 : I = 0
  · subst h0
    rw [if_pos rfl, aedeca_coeff_expLin]
    have hs : ∀ j ∈ Finset.univ, lam j * (if (0 : Fin S.g →₀ ℕ) = Finsupp.single j 1 then (1 : Cp)
        else 0) = 0 := fun j _ => by
      rw [if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), mul_zero]
    rw [Finset.sum_eq_zero hs]
    simp [hB]
  rw [if_neg h0]
  by_cases h1 : ∃ i, I = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := h1
    have hs : ∑ j, lam j * (if Finsupp.single i 1 = Finsupp.single j 1 then (1 : Cp) else 0) =
        lam i := by
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, mul_one]
      · intro j _ hji
        rw [if_neg (fun h => hji ((Finsupp.single_left_inj one_ne_zero).mp h).symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hc : MvPowerSeries.coeff (Finsupp.single i 1) (S.expLin lam) = lam i := by
      rw [aedeca_coeff_expLin, Fintype.prod_eq_mul_prod_compl i, Finset.prod_eq_one]
      · simp
      · intro j hj
        rw [Finset.mem_compl, Finset.mem_singleton] at hj
        rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
        simp
    rw [hs, hc, sub_zero, sub_self, norm_zero, zero_mul]
    exact hB
  push Not at h1
  have hs : ∑ j, lam j * (if I = Finsupp.single j 1 then (1 : Cp) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [if_neg (h1 j), mul_zero]
  rw [hs, sub_zero, sub_zero]
  have hw := gaussWeightTerm_exp S lam I
  unfold gaussWeightTerm at hw
  rw [hw]
  have hfac1 : ∀ j, (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ ≤ 1 := fun j =>
    (w_factor_le S _ 0 (hr0 j) (hlam j) _).trans (pow_le_one₀ (div_nonneg (hr0 j) hom.le)
      ((div_le_one hom).mpr (hlam j).le))
  have hfn : ∀ j, 0 ≤ (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ :=
    fun j => w_factor_nonneg S lam j _
  obtain ⟨j0, hj0⟩ : ∃ j, I j ≠ 0 := by
    by_contra h; push Not at h; exact h0 (Finsupp.ext h)
  by_cases h2 : 2 ≤ I j0
  · rw [Fintype.prod_eq_mul_prod_compl j0]
    calc (S.rad j0 * ‖lam j0‖) ^ (I j0) / ‖((I j0).factorial : Cp)‖ *
          ∏ j ∈ {j0}ᶜ, (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖
        ≤ (S.rad j0 * ‖lam j0‖) ^ 2 / expConvergenceRadius p * 1 :=
          mul_le_mul (w_factor_sq S _ (hr0 j0) (hlam j0) _ h2)
            (Finset.prod_le_one₀ (fun j _ => hfn j) (fun j _ => hfac1 j))
            (Finset.prod_nonneg fun j _ => hfn j) (div_nonneg (sq_nonneg _) hom.le)
      _ ≤ Y ^ 2 / expConvergenceRadius p := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr0 j0) (hmax j0) 2) hom.le
  · have hI1 : I j0 = 1 := by omega
    obtain ⟨j1, hj1, hj10⟩ : ∃ j, j ≠ j0 ∧ I j ≠ 0 := by
      by_contra h
      push Not at h
      apply h1 j0
      ext j
      by_cases hj : j = j0
      · subst hj; rw [Finsupp.single_eq_same, hI1]
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; exact h j hj
    rw [Fintype.prod_eq_mul_prod_compl j0, ← Finset.mul_prod_erase _ _
      (show j1 ∈ ({j0}ᶜ : Finset (Fin S.g)) by simpa using hj1)]
    have hf0 : (S.rad j0 * ‖lam j0‖) ^ (I j0) / ‖((I j0).factorial : Cp)‖ ≤ Y :=
      (w_factor_le' S _ (hr0 j0) (hlam j0) _ hj0).trans (hmax j0)
    have hf1 : (S.rad j1 * ‖lam j1‖) ^ (I j1) / ‖((I j1).factorial : Cp)‖ ≤ Y :=
      (w_factor_le' S _ (hr0 j1) (hlam j1) _ hj10).trans (hmax j1)
    have hrest : ∏ j ∈ ({j0}ᶜ : Finset (Fin S.g)).erase j1,
        (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => hfn j) (fun j _ => hfac1 j)
    calc _ ≤ Y * (Y * 1) := mul_le_mul hf0 (mul_le_mul hf1 hrest
            (Finset.prod_nonneg fun j _ => hfn j) hY0) (mul_nonneg (hfn j1)
            (Finset.prod_nonneg fun j _ => hfn j)) hY0
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ 2 / expConvergenceRadius p := by
          rw [le_div_iff₀ hom]
          exact mul_le_of_le_one_right (sq_nonneg Y) padicExpRadius_le_one

theorem w_lin_approx (t : padicRationalSpace p S.h) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, p ^ k • t ∈ aedeca_small S ∧
      S.gauss (MvPowerSeries.C (((p : Cp) ^ k)⁻¹) * (S.expLin (S.lin (p ^ k • t)) - 1) -
        linearFormSeries S (S.lin t)) ≤ ε := by
  classical
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpinv := inv_prime_lt_one₃ (p := p)
  have hr0 : ∀ j, 0 ≤ S.rad j * ‖S.lin t j‖ := fun j =>
    mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)
  set B : ℝ := ∑ j, S.rad j * ‖S.lin t j‖ + 1 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ j, S.rad j * ‖S.lin t j‖ := Finset.sum_nonneg fun j _ => hr0 j
    linarith
  have hBpos : 0 < B := by linarith
  have hle : ∀ j, S.rad j * ‖S.lin t j‖ ≤ B := fun j => by
    have := Finset.single_le_sum (f := fun j => S.rad j * ‖S.lin t j‖) (fun j _ => hr0 j)
      (Finset.mem_univ j)
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (lt_min (div_pos hom hBpos) (div_pos (mul_pos hε hom) (pow_pos hBpos 2))) hpinv
  have hk1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hk2 := lt_of_lt_of_le hk (min_le_right _ _)
  have hq0 : 0 ≤ (p : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hp0.le) k
  have hlin : ∀ j, S.lin (p ^ k • t) j = ((p : Cp) ^ k) * S.lin t j := fun j => by
    rw [w_lin_nsmul, Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
  have hw : ∀ j, S.rad j * ‖S.lin (p ^ k • t) j‖ = (p : ℝ)⁻¹ ^ k * (S.rad j * ‖S.lin t j‖) :=
    fun j => by rw [hlin, norm_mul, norm_pow, S.norm_p]; ring
  have hsmall : ∀ j, S.rad j * ‖S.lin (p ^ k • t) j‖ < expConvergenceRadius p := by
    intro j
    rw [hw]
    calc (p : ℝ)⁻¹ ^ k * (S.rad j * ‖S.lin t j‖) ≤ (p : ℝ)⁻¹ ^ k * B :=
          mul_le_mul_of_nonneg_left (hle j) hq0
      _ < expConvergenceRadius p / B * B := mul_lt_mul_of_pos_right hk1 hBpos
      _ = expConvergenceRadius p := div_mul_cancel₀ _ hBpos.ne'
  refine ⟨k, (aedeca_mem_small S).mpr hsmall, ?_⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun j => S.rad j * ‖S.lin (p ^ k • t) j‖) Finset.univ_nonempty
  have hest := w_exp_sub_lin (S.lin (p ^ k • t)) hsmall i0
    (fun j => hi0 j (Finset.mem_univ j))
  have hL : linearFormSeries S (S.lin (p ^ k • t)) =
      MvPowerSeries.C ((p : Cp) ^ k) * linearFormSeries S (S.lin t) := by
    rw [linearFormSeries, linearFormSeries, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlin, map_mul, mul_assoc]
  have hpk : ((p : Cp) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have heq : MvPowerSeries.C (((p : Cp) ^ k)⁻¹) * (S.expLin (S.lin (p ^ k • t)) - 1) -
      linearFormSeries S (S.lin t) = MvPowerSeries.C (((p : Cp) ^ k)⁻¹) *
        (S.expLin (S.lin (p ^ k • t)) - 1 - linearFormSeries S (S.lin (p ^ k • t))) := by
    have hc : MvPowerSeries.C (((p : Cp) ^ k)⁻¹) * MvPowerSeries.C ((p : Cp) ^ k) = (1 : S.PS) := by
      rw [← map_mul, inv_mul_cancel₀ hpk, map_one]
    rw [hL]
    linear_combination (linearFormSeries S (S.lin t)) * hc
  rw [heq, gauss_C_mul₂, norm_inv, norm_pow, S.norm_p]
  have hY : S.rad i0 * ‖S.lin (p ^ k • t) i0‖ ≤ (p : ℝ)⁻¹ ^ k * B := by
    rw [hw]; exact mul_le_mul_of_nonneg_left (hle i0) hq0
  have hY0 : 0 ≤ S.rad i0 * ‖S.lin (p ^ k • t) i0‖ :=
    mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _)
  have hqpos : 0 < (p : ℝ)⁻¹ ^ k := pow_pos (inv_pos.mpr hp0) k
  calc ((p : ℝ)⁻¹ ^ k)⁻¹ * S.gauss (S.expLin (S.lin (p ^ k • t)) - 1 -
        linearFormSeries S (S.lin (p ^ k • t)))
      ≤ ((p : ℝ)⁻¹ ^ k)⁻¹ * ((S.rad i0 * ‖S.lin (p ^ k • t) i0‖) ^ 2 / expConvergenceRadius p) :=
        mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr hq0)
    _ ≤ ((p : ℝ)⁻¹ ^ k)⁻¹ * (((p : ℝ)⁻¹ ^ k * B) ^ 2 / expConvergenceRadius p) := by
        gcongr
    _ = (p : ℝ)⁻¹ ^ k * B ^ 2 / expConvergenceRadius p := by
        field_simp
    _ ≤ ε * expConvergenceRadius p / B ^ 2 * B ^ 2 / expConvergenceRadius p := by
        gcongr
    _ = ε := by field_simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
