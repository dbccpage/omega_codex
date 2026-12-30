import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.TatePolynomials

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Lat

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial Filter

noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem nat_div_le_div_add_one_of_add_eq (n j k D : ℕ) (hD : 0 < D) (hjk : j + k = n) (hj : j < D) :
    n / D ≤ k / D + 1 := by
  have h1 : n ≤ k + D := by omega
  calc n / D ≤ (k + D) / D := Nat.div_le_div_right h1
    _ = k / D + 1 := Nat.add_div_right k hD

theorem norm_coeff_inv_polyToOneVarSeries_le (q : F[X]) (hq : (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) < 1) :
    ∀ n : ℕ, ∀ t : Fin 1 →₀ ℕ, t 0 = n →
      ‖MvPowerSeries.coeff t (polyToOneVarSeries q)⁻¹‖ ≤
        (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) ^ (n / (q.natDegree + 1)) := by
  classical
  set r : ℝ := (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) with hr
  have r0 : 0 ≤ r := NNReal.coe_nonneg _
  set D := q.natDegree + 1 with hD
  have hD0 : 0 < D := Nat.succ_pos _
  have hc : ∀ j, 1 ≤ j → ‖q.coeff j‖ ≤ r := by
    intro j hj
    have : (q - 1).coeff j = q.coeff j := by
      rw [coeff_sub, coeff_one, if_neg (by omega), sub_zero]
    rw [← this]; exact AbsoluteGrothendieck.coeff_le_gaussP (q - 1) j
  have hq0 : ‖q.coeff 0‖ = 1 := by
    have h1 : ‖(q - 1).coeff 0‖ < 1 := lt_of_le_of_lt (AbsoluteGrothendieck.coeff_le_gaussP (q - 1) 0) hq
    have : q.coeff 0 = 1 + (q - 1).coeff 0 := by rw [coeff_sub, coeff_one_zero]; ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h1.ne'),
      norm_one]
    exact max_eq_left h1.le
  have hcc : MvPowerSeries.constantCoeff (polyToOneVarSeries q) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ps]
    intro h
    have h' : q.coeff 0 = 0 := by simpa using h
    rw [h', norm_zero] at hq0; exact zero_ne_one hq0
  have hmul := MvPowerSeries.mul_inv_cancel (polyToOneVarSeries q) hcc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have t0 : t = 0 := by rw [finsupp_fin_one_eq_single₄ t, ht]; simp
    subst t0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ps, norm_inv]
    simp [hq0]
  · have hsum := congrArg (MvPowerSeries.coeff t) hmul
    have tne : t ≠ 0 := by intro h; rw [h] at ht; simp at ht; omega
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one, if_neg tne] at hsum
    have hmem : ((0 : Fin 1 →₀ ℕ), t) ∈ Finset.HasAntidiagonal.antidiagonal t := by simp
    rw [← Finset.add_sum_erase _ _ hmem, coeff_ps] at hsum
    have key : ‖q.coeff 0 * MvPowerSeries.coeff t (polyToOneVarSeries q)⁻¹‖ ≤ r ^ (n / D) := by
      rw [Finsupp.coe_zero, Pi.zero_apply] at hsum
      have e := eq_neg_of_add_eq_zero_left hsum
      dsimp only at e
      rw [e, norm_neg]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg r0 _)
      intro p hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hne, hpt⟩ := hp
      have hjk : p.1 0 + p.2 0 = n := by rw [← ht, ← hpt]; rfl
      have hj : 1 ≤ p.1 0 := by
        by_contra h0
        have h1 : p.1 = 0 := by rw [finsupp_fin_one_eq_single₄ p.1]; simp; omega
        apply hne
        have h2 : p.2 = t := by rw [← hpt, h1, zero_add]
        exact Prod.ext h1 h2
      rw [coeff_ps, norm_mul]
      by_cases hdeg : q.natDegree < p.1 0
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, norm_zero, zero_mul]
        exact pow_nonneg r0 _
      · have hk := ih (p.2 0) (by omega) p.2 rfl
        calc ‖q.coeff (p.1 0)‖ * ‖MvPowerSeries.coeff p.2 (polyToOneVarSeries q)⁻¹‖
            ≤ r * r ^ (p.2 0 / D) := mul_le_mul (hc _ hj) hk (norm_nonneg _) r0
          _ = r ^ (p.2 0 / D + 1) := by ring
          _ ≤ r ^ (n / D) := pow_le_pow_of_le_one r0 hq.le
              (nat_div_le_div_add_one_of_add_eq n (p.1 0) (p.2 0) D hD0 hjk (by omega))
    rwa [norm_mul, hq0, one_mul] at key

theorem inv_restricted (q : F[X]) (hq : (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) < 1) :
    MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (polyToOneVarSeries q)⁻¹ := by
  unfold MvPowerSeries.IsRestricted
  simp only [finsupp_fin_one_prod_one_pow₂, mul_one]
  have r0 : 0 ≤ (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) := NNReal.coe_nonneg _
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := by
    intro s t h; rw [finsupp_fin_one_eq_single₄ s, finsupp_fin_one_eq_single₄ t]; simp only at h; rw [h]
  have h1 : Tendsto (fun t : Fin 1 →₀ ℕ => t 0) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have h2 : Tendsto (fun t : Fin 1 →₀ ℕ => (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) ^ (t 0 / (q.natDegree + 1)))
      cofinite (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one r0 hq).comp
      ((Nat.tendsto_div_const_atTop (Nat.succ_ne_zero _)).comp h1)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_coeff_inv_polyToOneVarSeries_le q hq (t 0) t rfl) h2

theorem isUnit_near_one (q : F[X]) (hq : (AbsoluteGrothendieck.abGaussP (q - 1) : ℝ) < 1) :
    IsUnit (polyToTate q) := by
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    have h1 : ‖(q - 1).coeff 0‖ < 1 := lt_of_le_of_lt (AbsoluteGrothendieck.coeff_le_gaussP (q - 1) 0) hq
    rw [coeff_sub, h, coeff_one_zero, zero_sub, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  have hcc : MvPowerSeries.constantCoeff (polyToOneVarSeries q) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ps]
    simpa using hq0
  let u : tateAlgebraEqualRadius F 1 1 := ⟨(polyToOneVarSeries q)⁻¹, inv_restricted q hq⟩
  refine isUnit_iff_exists_inv.2 ⟨u, ?_⟩
  apply Subtype.ext
  show polyToOneVarSeries q * (polyToOneVarSeries q)⁻¹ = 1
  exact MvPowerSeries.mul_inv_cancel _ hcc

theorem isUnit_polyToTate_C (c : F) (hc : c ≠ 0) : IsUnit (polyToTate (Polynomial.C c)) :=
  (Polynomial.isUnit_C.2 hc.isUnit).map polyToTate

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Lat
