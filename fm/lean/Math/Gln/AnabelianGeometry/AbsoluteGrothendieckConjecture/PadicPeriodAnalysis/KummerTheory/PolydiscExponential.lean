import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscGaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

lemma expConvergenceRadius_defs_eq : expConvergenceRadius p = padicExpRadius p := rfl

include S in
lemma w_padic : extendsPadicNorm Cp p := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : n ≠ 0 := hn.ne'
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnd := Nat.not_dvd_ordCompl hp.out hne
  have hv : n.factorization p = padicValNat p n := Nat.factorization_def _ hp.out
  have h1 : ‖(n : Cp)‖ = ((p : ℝ)⁻¹) ^ (padicValNat p n) := by
    conv_lhs => rw [← hdec]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, S.norm_p, aedeca_norm_coprime S.norm_p hnd,
      mul_one, hv]
  rw [h1, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hne), padicValRat.of_nat,
    Rat.cast_zpow, Rat.cast_natCast, zpow_neg, zpow_natCast, inv_pow]

include S in
lemma w_factor_le (x r : ℝ) (hx : 0 ≤ x) (hr : x < expConvergenceRadius p) (n : ℕ) :
    x ^ n / ‖(n.factorial : Cp)‖ ≤ (x / expConvergenceRadius p) ^ n := by
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  rw [div_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg hx _) (pow_pos hom _) (componentDecomposition_lemma2 S.norm_p n)

include S in
lemma w_factor_le' (x : ℝ) (hx : 0 ≤ x) (hr : x < expConvergenceRadius p) (n : ℕ) (hn : n ≠ 0) :
    x ^ n / ‖(n.factorial : Cp)‖ ≤ x := by
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hf := norm_factorial (w_padic S) (p := p) n
  rw [← expConvergenceRadius_defs_eq] at hf
  have hfpos : 0 < ‖(n.factorial : Cp)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [div_le_iff₀ hfpos]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hf
  calc x ^ (k + 1) = x * x ^ k := by ring
    _ ≤ x * expConvergenceRadius p ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr.le k) hx
    _ ≤ x * ‖((k + 1).factorial : Cp)‖ := mul_le_mul_of_nonneg_left hf hx

lemma gaussWeightTerm_exp (lam : Fin S.g → Cp) (I : Fin S.g →₀ ℕ) :
    gaussWeightTerm S (S.expLin lam) I =
      ∏ j, (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ := by
  unfold gaussWeightTerm
  rw [aedeca_coeff_expLin, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, mul_pow]
  ring

lemma w_factor_nonneg (lam : Fin S.g → Cp) (j : Fin S.g) (n : ℕ) :
    0 ≤ (S.rad j * ‖lam j‖) ^ n / ‖(n.factorial : Cp)‖ :=
  div_nonneg (pow_nonneg (mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) _) (norm_nonneg _)

variable {S}

theorem w_exp_mem {F : Subfield Cp} (lam : Fin S.g → Cp) (hF : ∀ j, lam j ∈ F)
    (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p) : S.expLin lam ∈ S.PolydiscTateAlgebra F := by
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  refine Subring.mem_inf.2 ⟨?_, ?_⟩
  ·
    set ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p) with hρ
    have hρ0 : 0 ≤ ρ := le_trans (div_nonneg (mul_nonneg (aedeca_rad_pos S 0).le (norm_nonneg _))
      hom.le) (Finset.le_sup' (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p) (Finset.mem_univ 0))
    have hρ1 : ρ < 1 := by
      rw [hρ, Finset.sup'_lt_iff]
      intro j _
      rw [div_lt_one hom]; exact hlam j
    have hfac : ∀ j n, (S.rad j * ‖lam j‖) ^ n / ‖(n.factorial : Cp)‖ ≤ ρ ^ n := by
      intro j n
      refine (w_factor_le S _ 0 (mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _))
        (hlam j) n).trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg (aedeca_rad_pos S j).le
        (norm_nonneg _)) hom.le) (Finset.le_sup' (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p)
        (Finset.mem_univ j)) n)
    show Tendsto (gaussWeightTerm S (S.expLin lam)) cofinite (nhds 0)
    rw [NormedAddCommGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hρ1
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin S.g => K))).subset ?_
    intro I hI
    simp only [Set.mem_setOf_eq, not_lt] at hI
    rw [Set.mem_Iic, Finsupp.le_def]
    intro j
    by_contra hj
    push Not at hj
    have hK' : (Finsupp.equivFunOnFinite.symm fun _ : Fin S.g => K) j = K := rfl
    rw [hK'] at hj
    have hlt : gaussWeightTerm S (S.expLin lam) I < ε := by
      rw [gaussWeightTerm_exp, Fintype.prod_eq_mul_prod_compl j]
      calc (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ *
            ∏ i ∈ {j}ᶜ, (S.rad i * ‖lam i‖) ^ (I i) / ‖((I i).factorial : Cp)‖
          ≤ ρ ^ (I j) * 1 := by
            apply mul_le_mul (hfac j _) _ (Finset.prod_nonneg fun i _ =>
              w_factor_nonneg S lam i _) (pow_nonneg hρ0 _)
            exact Finset.prod_le_one₀ (fun i _ => w_factor_nonneg S lam i _)
              (fun i _ => (hfac i _).trans (pow_le_one₀ hρ0 hρ1.le))
        _ = ρ ^ (I j) := mul_one _
        _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ1.le hj.le
        _ < ε := hK
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussWeightTerm_nonneg S _ I)] at hI
    linarith
  · intro I
    show coeff I (S.expLin lam) ∈ F
    rw [aedeca_coeff_expLin]
    exact prod_mem fun j _ => div_mem (pow_mem (hF j) _) (natCast_mem F _)

theorem w_exp_sub_one (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p)
    (i0 : Fin S.g) (hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖) :
    S.gauss (S.expLin lam - 1) = S.rad i0 * ‖lam i0‖ := by
  classical
  have hE : S.expLin lam ∈ S.PolydiscTateAlgebra ⊤ := w_exp_mem lam (fun _ => Subfield.mem_top _) hlam
  have hE1 : S.expLin lam - 1 ∈ S.PolydiscTateAlgebra ⊤ := sub_mem hE (one_mem _)
  have hY0 : 0 ≤ S.rad i0 * ‖lam i0‖ := mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _)
  apply le_antisymm
  · apply w_gauss_le
    intro I
    by_cases hI : I = 0
    · subst hI
      unfold gaussWeightTerm
      rw [map_sub, coeff_one, if_pos rfl, aedeca_coeff_expLin]
      simp [hY0]
    · have hcoeff : coeff I (S.expLin lam - 1) = coeff I (S.expLin lam) := by
        rw [map_sub, coeff_one, if_neg hI, sub_zero]
      have hw : gaussWeightTerm S (S.expLin lam - 1) I = gaussWeightTerm S (S.expLin lam) I := by
        unfold gaussWeightTerm; rw [hcoeff]
      rw [hw, gaussWeightTerm_exp]
      obtain ⟨j0, hj0⟩ : ∃ j, I j ≠ 0 := by
        by_contra h; push Not at h; exact hI (Finsupp.ext h)
      rw [Fintype.prod_eq_mul_prod_compl j0]
      have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
      calc (S.rad j0 * ‖lam j0‖) ^ (I j0) / ‖((I j0).factorial : Cp)‖ *
            ∏ i ∈ {j0}ᶜ, (S.rad i * ‖lam i‖) ^ (I i) / ‖((I i).factorial : Cp)‖
          ≤ (S.rad i0 * ‖lam i0‖) * 1 := by
            apply mul_le_mul _ _ (Finset.prod_nonneg fun i _ => w_factor_nonneg S lam i _)
              hY0
            · exact (w_factor_le' S _ (mul_nonneg (aedeca_rad_pos S j0).le (norm_nonneg _))
                (hlam j0) _ hj0).trans (hmax j0)
            · refine Finset.prod_le_one₀ (fun i _ => w_factor_nonneg S lam i _) fun i _ => ?_
              refine (w_factor_le S _ 0 (mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _))
                (hlam i) _).trans (pow_le_one₀ (div_nonneg (mul_nonneg (aedeca_rad_pos S i).le
                (norm_nonneg _)) hom.le) ?_)
              rw [div_le_one hom]; exact (hlam i).le
        _ = S.rad i0 * ‖lam i0‖ := mul_one _
  · have h := gaussWeightTerm_le S hE1 (Finsupp.single i0 1)
    have hne : (Finsupp.single i0 1 : Fin S.g →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hw : gaussWeightTerm S (S.expLin lam - 1) (Finsupp.single i0 1) = S.rad i0 * ‖lam i0‖ := by
      have hcoeff : coeff (Finsupp.single i0 1) (S.expLin lam - 1) =
          coeff (Finsupp.single i0 1) (S.expLin lam) := by
        rw [map_sub, coeff_one, if_neg hne, sub_zero]
      rw [show gaussWeightTerm S (S.expLin lam - 1) (Finsupp.single i0 1) =
        gaussWeightTerm S (S.expLin lam) (Finsupp.single i0 1) by unfold gaussWeightTerm; rw [hcoeff]]
      rw [gaussWeightTerm_exp, Fintype.prod_eq_mul_prod_compl i0, Finset.prod_eq_one]
      · simp
      · intro j hj
        rw [Finset.mem_compl, Finset.mem_singleton] at hj
        rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
        simp
    rw [hw] at h
    exact h

theorem w_exp_gauss (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p)
    (i0 : Fin S.g) (hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖) :
    S.gauss (S.expLin lam) = 1 := by
  have hE : S.expLin lam ∈ S.PolydiscTateAlgebra ⊤ := w_exp_mem lam (fun _ => Subfield.mem_top _) hlam
  have e : S.expLin lam = 1 + (S.expLin lam - 1) := by ring
  rw [e, w_gauss_add_eq S (one_mem _) (sub_mem hE (one_mem _)), w_gauss_one]
  rw [w_gauss_one, w_exp_sub_one lam hlam i0 hmax]
  exact lt_of_lt_of_le (hlam i0) padicExpRadius_le_one

theorem w_pderiv_exp (lam : Fin S.g → Cp) (i : Fin S.g) :
    pderiv (R := Cp) i (S.expLin lam) = C (lam i) * S.expLin lam := by
  classical
  ext m
  rw [coeff_pderiv, coeff_C_mul, aedeca_coeff_expLin, aedeca_coeff_expLin,
    Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
  have hrest : ∏ j ∈ {i}ᶜ, lam j ^ ((m + Finsupp.single i 1 : Fin S.g →₀ ℕ) j) /
      (((m + Finsupp.single i 1 : Fin S.g →₀ ℕ) j).factorial : Cp) =
      ∏ j ∈ {i}ᶜ, lam j ^ (m j) / ((m j).factorial : Cp) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_compl, Finset.mem_singleton] at hj
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hj), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  have h1 : ((m i : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  have h2 : ((m i).factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
  ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
