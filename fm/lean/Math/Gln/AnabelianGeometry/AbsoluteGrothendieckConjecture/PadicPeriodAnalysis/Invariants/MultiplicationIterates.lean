import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

section WB

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] {σ : Type}

theorem multiIndexTotalDegree_eq_degree₄ {g : ℕ} (I : Fin g →₀ ℕ) : multiIndexTotalDegree I = I.degree := rfl

theorem norm_finsum_le {α : Type*} (f : α → Cp) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, ‖f a‖ ≤ M) : ‖finsum f‖ ≤ M := by
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum f hf]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun a _ => h a
  · rw [finsum_of_infinite_support hf, norm_zero]
    exact hM

def hasWeightedCoeffBound (p : ℕ) (F : MvPowerSeries σ Cp) (m : ℤ) : Prop :=
  ∀ J : σ →₀ ℕ, ‖coeff J F‖ ≤ (p : ℝ) ^ ((J.degree : ℤ) - m)

variable {p : ℕ} (hp : 1 < p)
include hp

theorem hasWeightedCoeffBound_mul₂ {F G : MvPowerSeries σ Cp} {a b : ℤ} (hF : hasWeightedCoeffBound p F a)
    (hG : hasWeightedCoeffBound p G b) : hasWeightedCoeffBound p (F * G) (a + b) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_one.trans hp)
  intro J
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  calc ‖coeff x.1 F‖ * ‖coeff x.2 G‖
      ≤ (p : ℝ) ^ ((x.1.degree : ℤ) - a) * (p : ℝ) ^ ((x.2.degree : ℤ) - b) :=
        mul_le_mul (hF _) (hG _) (norm_nonneg _) (by positivity)
    _ = (p : ℝ) ^ ((J.degree : ℤ) - (a + b)) := by
        rw [← zpow_add₀ hp0.ne', ← hx, map_add]
        congr 1
        push_cast
        ring

theorem hasWeightedCoeffBound_one₂ : hasWeightedCoeffBound p (1 : MvPowerSeries σ Cp) 0 := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  intro J
  rw [coeff_one]
  split_ifs
  · rw [norm_one, sub_zero]
    exact one_le_zpow₀ hp1 (by positivity)
  · rw [norm_zero]
    positivity

theorem hasWeightedCoeffBound_pow₂ {F : MvPowerSeries σ Cp} {a : ℤ} (hF : hasWeightedCoeffBound p F a) :
    ∀ k : ℕ, hasWeightedCoeffBound p (F ^ k) (k * a) := by
  intro k
  induction k with
  | zero => simpa using hasWeightedCoeffBound_one₂ (Cp := Cp) (σ := σ) hp
  | succ k ih =>
    rw [pow_succ]
    have := hasWeightedCoeffBound_mul₂ hp ih hF
    convert this using 1
    push_cast
    ring

theorem hasWeightedCoeffBound_prod₂ (F : σ → MvPowerSeries σ Cp) {a : ℤ} (hF : ∀ s, hasWeightedCoeffBound p (F s) a)
    (d : σ →₀ ℕ) : hasWeightedCoeffBound p (d.prod fun s e => F s ^ e) (d.degree * a) := by
  classical
  have key : ∀ t : Finset σ, hasWeightedCoeffBound p (∏ s ∈ t, F s ^ d s) ((∑ s ∈ t, d s : ℕ) * a) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hasWeightedCoeffBound_one₂ (Cp := Cp) (σ := σ) hp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have := hasWeightedCoeffBound_mul₂ hp (hasWeightedCoeffBound_pow₂ hp (hF x) (d x)) ih
      convert this using 1
      push_cast
      ring
  have := key d.support
  rw [Finsupp.prod]
  convert this using 2
  rw [Finsupp.degree_apply]

end WB

section Pp

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem powerSeriesFamilyIterate_succ {S : W4Base p Cp G} (pp : Fin S.g → MvPowerSeries (Fin S.g) Cp)
    (m : ℕ) (i : Fin S.g) : S.powerSeriesFamilyIterate pp (m + 1) i = subst (S.powerSeriesFamilyIterate pp m) (pp i) := rfl

theorem constantCoeff_powerSeriesFamilyIterate {S : W4Base p Cp G} (D : LeafData S) :
    ∀ m i, constantCoeff (S.powerSeriesFamilyIterate D.pp m i) = 0 := by
  intro m
  induction m with
  | zero => intro i; simp [W4Base.powerSeriesFamilyIterate]
  | succ m ih =>
    intro i
    rw [powerSeriesFamilyIterate_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih (D.leafSeriesConstantCoeff i)

theorem hasSubst_powerSeriesFamilyIterate {S : W4Base p Cp G} (D : LeafData S) (m : ℕ) :
    HasSubst (S.powerSeriesFamilyIterate D.pp m) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_powerSeriesFamilyIterate D m)

theorem exists_eq_single_of_degree_eq_one₃ {σ : Type} (d : σ →₀ ℕ) (hd : d.degree = 1) :
    ∃ j, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
  have hle : d j ≤ d.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
  have hj1 : d j = 1 := by simp at hj; omega
  have hsle : Finsupp.single j 1 ≤ d := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [← h, hj1]
    · exact Nat.zero_le _
  refine ⟨j, ?_⟩
  have hsum : d = (d - Finsupp.single j 1) + Finsupp.single j 1 := (tsub_add_cancel_of_le hsle).symm
  have hdeg : (d - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree hsum
    rw [map_add, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at hdeg
  rw [hsum, hdeg, zero_add]

theorem iterate_mul_p_weighted_coeff_bound {S : W4Base p Cp G} (D : LeafData S) :
    ∀ m : ℕ, 1 ≤ m → ∀ i, hasWeightedCoeffBound p (S.powerSeriesFamilyIterate D.pp m i) m := by
  classical
  have hpr : p.Prime := Fact.out
  have hp : 1 < p := hpr.one_lt
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro i J
    rw [powerSeriesFamilyIterate_succ]
    have hX : S.powerSeriesFamilyIterate D.pp 0 = fun s => (X s : MvPowerSeries (Fin S.g) Cp) := rfl
    rw [hX, subst_self]
    simp only [id, Nat.cast_one]
    by_cases hJ : J = 0
    · rw [hJ, coeff_zero_eq_constantCoeff_apply, D.leafSeriesConstantCoeff, norm_zero]
      positivity
    · have h1 : 1 ≤ J.degree := by
        rcases Nat.eq_zero_or_pos J.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff J).mp h) hJ
        · exact h
      calc ‖coeff J (D.pp i)‖ ≤ 1 := D.leafSeriesIntegral i J
        _ ≤ (p : ℝ) ^ ((J.degree : ℤ) - 1) := one_le_zpow₀ hp1 (by omega)
  | succ m hm ih =>
    intro i J
    rw [powerSeriesFamilyIterate_succ, coeff_subst (hasSubst_powerSeriesFamilyIterate D m)]
    refine norm_finsum_le _ (by positivity) fun d => ?_
    have hprod := hasWeightedCoeffBound_prod₂ hp (S.powerSeriesFamilyIterate D.pp m) ih d J
    rw [smul_eq_mul, norm_mul]
    by_cases hd0 : d = 0
    · rw [hd0, coeff_zero_eq_constantCoeff_apply, D.leafSeriesConstantCoeff, norm_zero, zero_mul]
      positivity
    have hdeg1 : 1 ≤ d.degree := by
      rcases Nat.eq_zero_or_pos d.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff d).mp h) hd0
      · exact h
    rcases Nat.eq_or_lt_of_le hdeg1 with hd1 | hd2
    · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one₃ d hd1.symm
      have hc : ‖coeff (Finsupp.single j 1) (D.pp i)‖ ≤ (p : ℝ)⁻¹ := by
        rw [D.linearity_property]
        split_ifs
        · rw [hnp]
        · rw [norm_zero]; positivity
      rw [← hd1] at hprod
      calc ‖coeff (Finsupp.single j 1) (D.pp i)‖ *
            ‖coeff J ((Finsupp.single j 1).prod fun s e => S.powerSeriesFamilyIterate D.pp m s ^ e)‖
          ≤ (p : ℝ)⁻¹ * (p : ℝ) ^ ((J.degree : ℤ) - ((1 : ℕ) * (m : ℤ))) :=
            mul_le_mul hc hprod (norm_nonneg _) (by positivity)
        _ = (p : ℝ) ^ ((J.degree : ℤ) - ((m + 1 : ℕ) : ℤ)) := by
            rw [← zpow_neg_one, ← zpow_add₀ hp0.ne']
            congr 1
            push_cast
            ring
    · have hc : ‖coeff d (D.pp i)‖ ≤ 1 := D.leafSeriesIntegral i d
      calc ‖coeff d (D.pp i)‖ * ‖coeff J (d.prod fun s e => S.powerSeriesFamilyIterate D.pp m s ^ e)‖
          ≤ 1 * (p : ℝ) ^ ((J.degree : ℤ) - ((d.degree : ℕ) * (m : ℤ))) :=
            mul_le_mul hc hprod (norm_nonneg _) zero_le_one
        _ ≤ (p : ℝ) ^ ((J.degree : ℤ) - ((m + 1 : ℕ) : ℤ)) := by
            rw [one_mul]
            apply zpow_le_zpow_right₀ hp1
            have : (2 : ℤ) ≤ d.degree := by exact_mod_cast hd2
            have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
            push_cast
            nlinarith

end Pp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
