import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Conditional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.PowersNearOne

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem normedFieldExpSeries_sub_one_le {lam : Fin S.g → Cp} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlam : ∀ i, ‖lam i‖ * S.rad i ≤ θ * expConvergenceRadius p) :
    S.gauss (S.expLin lam - 1) ≤ θ := by
  classical
  have hom := componentDecomposition_lemma1 (p := p)
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hθ0 fun J => ?_
  by_cases hJ : J = 0
  · subst hJ
    have : coeff (0 : Fin S.g →₀ ℕ) (S.expLin lam - 1) = 0 := by
      rw [map_sub, aedeca_coeff_expLin, coeff_one, if_pos rfl]
      simp
    rw [this, norm_zero, zero_mul]; exact hθ0
  · have hc : coeff J (S.expLin lam - 1) = coeff J (S.expLin lam) := by
      rw [map_sub, coeff_one, if_neg hJ, sub_zero]
    rw [hc, aedeca_coeff_expLin, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      ← Finset.prod_mul_distrib]
    have hterm : ∀ i, ‖lam i ^ J i / ((J i).factorial : Cp)‖ * S.rad i ^ J i ≤ θ ^ J i := by
      intro i
      have hf : (0 : ℝ) < ‖(((J i).factorial : ℕ) : Cp)‖ :=
        norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      rw [norm_div, norm_pow, div_mul_eq_mul_div, ← mul_pow, div_le_iff₀ hf]
      calc (‖lam i‖ * S.rad i) ^ J i ≤ (θ * expConvergenceRadius p) ^ J i :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (aedeca_rad_pos S i).le) (hlam i) _
        _ = θ ^ J i * expConvergenceRadius p ^ J i := mul_pow _ _ _
        _ ≤ θ ^ J i * ‖(((J i).factorial : ℕ) : Cp)‖ :=
            mul_le_mul_of_nonneg_left (componentDecomposition_lemma2 S.norm_p _) (pow_nonneg hθ0 _)
    calc ∏ i, ‖lam i ^ J i / ((J i).factorial : Cp)‖ * S.rad i ^ J i ≤ ∏ i, θ ^ J i :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
            (pow_nonneg (aedeca_rad_pos S i).le _)) (fun i _ => hterm i)
      _ = θ ^ (∑ i, J i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ θ := by
          have hpos : 1 ≤ ∑ i, J i := by
            by_contra h0
            push Not at h0
            apply hJ
            ext i
            have : J i ≤ ∑ i, J i := Finset.single_le_sum (f := fun i => J i)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            omega
          calc θ ^ (∑ i, J i) ≤ θ ^ 1 := pow_le_pow_of_le_one hθ0 hθ1 hpos
            _ = θ := pow_one θ

theorem lin_small_bound (F : padicRationalSpace p S.h →+ Cp) (hF : Continuous F) (N : ℕ)
    (t : padicRationalSpace p S.h) (ht : ∀ i, ‖t i‖ ≤ (p : ℝ) ^ (-(N : ℤ))) :
    ‖F t‖ ≤ (p : ℝ) ^ (-(N : ℤ)) * ∑ i, ‖F (Pi.single i 1)‖ := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set v : padicRationalSpace p S.h := fun i => (p : ℚ_[p]) ^ (-(N : ℤ)) * t i with hv
  have hvn : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    simp only [hv, norm_mul, norm_zpow, Padic.norm_p]
    have := ht i
    rw [inv_zpow', neg_neg, zpow_natCast]
    calc (p : ℝ) ^ N * ‖t i‖ ≤ (p : ℝ) ^ N * (p : ℝ) ^ (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have htv : t = (p ^ N : ℕ) • v := by
    funext i
    simp only [hv, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
  have hFv := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.lin_ball S.ι S.ι_cont F hF v hvn
  rw [htv, map_nsmul, nsmul_eq_mul, norm_mul, hFv]
  push_cast
  rw [norm_pow, S.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.unitBallEmbeddingExtend_norm S.ι S.ι_cont _)

theorem exponentIntegerApprox_thm : exponentIntegerApprox S := by
  intro n b hb ε hε
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hom := componentDecomposition_lemma1 (p := p)
  set θ : ℝ := min ε (1 / 2) with hθ
  have hθ0 : 0 < θ := lt_min hε (by norm_num)
  have hθ1 : θ ≤ 1 / 2 := min_le_right _ _
  set Λ : ℝ := ∑ j, (∑ i, ‖S.c j (Pi.single i 1)‖) * ‖S.ta j‖ +
    ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖ with hΛ
  set R : ℝ := ∑ i, S.rad i with hR
  have hΛ0 : 0 ≤ Λ := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
    (Finset.sum_nonneg fun i _ => norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => (aedeca_rad_pos S i).le
  have hradR : ∀ i, S.rad i ≤ R := fun i =>
    Finset.single_le_sum (f := S.rad) (fun i _ => (aedeca_rad_pos S i).le) (Finset.mem_univ i)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((p : ℝ)⁻¹) ^ N * ((Λ + 1) * (R + 1)) < θ * expConvergenceRadius p := by
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hθ0 hom)
      (by positivity : (0 : ℝ) < (Λ + 1) * (R + 1))) h1
    refine ⟨N, ?_⟩
    rwa [lt_div_iff₀ (by positivity)] at hN
  have hz : ∀ i, ‖(p : ℚ_[p]) ^ n * b i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have := hb i
    calc ((p : ℝ) ^ n)⁻¹ * ‖b i‖ ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  set z : Fin S.h → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ n * b i, hz i⟩ with hzdef
  set m : Fin S.h → ℤ := fun i => (PadicInt.appr (z i) (n + N) : ℤ) with hm
  refine ⟨m, ?_⟩
  set t := b - scaledLatticeVector S n m with ht
  have htn : ∀ i, ‖t i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    intro i
    have hspec := PadicInt.appr_spec (n + N) (z i)
    have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hspec
    have hz' : ((z i : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ n * b i := rfl
    have e : t i = (p : ℚ_[p]) ^ (-(n : ℤ)) *
        (((z i : ℤ_[p]) : ℚ_[p]) - ((PadicInt.appr (z i) (n + N) : ℕ) : ℚ_[p])) := by
      rw [hz', mul_sub, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero,
        one_mul]
      simp only [ht, hm, scaledLatticeVector, Pi.sub_apply]
      push_cast; ring
    have hnorm : ‖((z i : ℤ_[p]) : ℚ_[p]) - ((PadicInt.appr (z i) (n + N) : ℕ) : ℚ_[p])‖ =
        ‖z i - (PadicInt.appr (z i) (n + N) : ℤ_[p])‖ := by
      rw [PadicInt.norm_def]; push_cast; rfl
    rw [e, norm_mul, norm_zpow, Padic.norm_p, hnorm]
    calc ((p : ℝ)⁻¹) ^ (-(n : ℤ)) * ‖z i - (PadicInt.appr (z i) (n + N) : ℤ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ (-(n : ℤ)) * (p : ℝ) ^ (-((n + N : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (p : ℝ) ^ (-(N : ℤ)) := by
          rw [inv_zpow', neg_neg, ← zpow_add₀ (by positivity)]
          congr 1; push_cast; ring
  have hpN : (p : ℝ) ^ (-(N : ℤ)) = ((p : ℝ)⁻¹) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hlin : ∀ i, ‖S.lin t i‖ * S.rad i ≤ θ * expConvergenceRadius p := by
    intro i
    have hbound : ‖S.lin t i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) * Λ := by
      refine Fin.cases ?_ (fun l => ?_) i
      · show ‖S.be t‖ ≤ _
        unfold W4Base.be
        refine (norm_sum_le _ _).trans ?_
        have : ∀ j, ‖S.c j t * S.ta j‖ ≤
            (p : ℝ) ^ (-(N : ℤ)) * ((∑ i, ‖S.c j (Pi.single i 1)‖) * ‖S.ta j‖) := by
          intro j
          rw [norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (lin_small_bound S (S.c j) (S.c_cont j) N t htn) (norm_nonneg _)
        refine (Finset.sum_le_sum fun j _ => this j).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hΛ]
        have : 0 ≤ ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖ :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _
        linarith
      · show ‖S.up l t‖ ≤ _
        refine (lin_small_bound S (S.up l) (S.up_cont l) N t htn).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hΛ]
        have h1 : ∑ i, ‖S.up l (Pi.single i 1)‖ ≤ ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖ :=
          Finset.single_le_sum (f := fun l => ∑ i, ‖S.up l (Pi.single i 1)‖)
            (fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ l)
        have h2 : 0 ≤ ∑ j, (∑ i, ‖S.c j (Pi.single i 1)‖) * ‖S.ta j‖ :=
          Finset.sum_nonneg fun j _ => mul_nonneg
            (Finset.sum_nonneg fun i _ => norm_nonneg _) (norm_nonneg _)
        linarith
    calc ‖S.lin t i‖ * S.rad i ≤ ((p : ℝ) ^ (-(N : ℤ)) * Λ) * R :=
          mul_le_mul hbound (hradR i) (aedeca_rad_pos S i).le (by positivity)
      _ ≤ ((p : ℝ)⁻¹) ^ N * ((Λ + 1) * (R + 1)) := by
          rw [hpN, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ ≤ θ * expConvergenceRadius p := hN.le
  have hsmall : t ∈ aedeca_small S := by
    rw [aedeca_mem_small]
    intro i
    have := hlin i
    have h2 : θ * expConvergenceRadius p < expConvergenceRadius p := by
      have : θ < 1 := by linarith
      nlinarith
    rw [mul_comm]; linarith
  refine ⟨(mem_smallExponents_iff S).mpr hsmall, ?_⟩
  exact (normedFieldExpSeries_sub_one_le S hθ0.le (by linarith) hlin).trans (min_le_left _ _)

theorem groupRingComponentBound_holds : SubfieldGroupRingComponentBound S := subfieldGroupRingComponentBound_thm S (exponentIntegerApprox_thm S)

theorem gaussFieldComponentBound_of_lift_of_multiplicative (hlift : componentBoundLiftToTate S) (apply_eq_root_pow_mul : AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNormMultiplicative S) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.gaussFieldComponentBound S :=
  hlift apply_eq_root_pow_mul (groupRingComponentBound_holds S)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
