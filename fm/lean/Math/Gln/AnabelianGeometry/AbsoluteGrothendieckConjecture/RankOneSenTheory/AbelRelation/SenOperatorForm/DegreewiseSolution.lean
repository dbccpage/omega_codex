import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.Eigenvectors

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem coeff_mulPPullback_eq_zero_of_degree_lt {R : Type*} [CommRing R] {h : ℕ} (g : MvPowerSeries (Fin h) R) (n : ℕ)
    (hg : ∀ d' : Fin h →₀ ℕ, d'.degree < n → coeff d' g = 0) (d : Fin h →₀ ℕ) (hd : d.degree < n) :
    coeff d (mulPPullback p R g) = 0 := by
  classical
  unfold mulPPullback
  rw [coeff_subst (hasSubst_one_add_X_pow_sub_one p R h)]
  refine finsum_eq_zero_of_forall_eq_zero fun d' => ?_
  by_cases hlt : d'.degree < n
  · rw [hg d' hlt, zero_smul]
  · rw [prod_pow_eq_prod_geom_sum_mul_monomial, coeff_mul_monomial, if_neg, smul_zero]
    intro hle
    have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add] at h1
    omega

def degreeCorrection (p : ℕ) [Fact p.Prime] {h : ℕ} (n : ℕ) (r : MvPowerSeries (Fin h) ℚ_[p]) :
    MvPowerSeries (Fin h) ℚ_[p] :=
  fun d => if d.degree = n + 1 then (1 - (p : ℚ_[p]) ^ n)⁻¹ * coeff d r else 0

def twistedEquationApprox (p : ℕ) [Fact p.Prime] {h : ℕ} (bQ : MvPowerSeries (Fin h) ℚ_[p]) :
    ℕ → MvPowerSeries (Fin h) ℚ_[p]
  | 0 => 0
  | n + 1 => twistedEquationApprox p bQ n + degreeCorrection p n
      (bQ - (twistedEquationApprox p bQ n - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] (twistedEquationApprox p bQ n)))

theorem coeff_degreeCorrection {h : ℕ} (n : ℕ) (r : MvPowerSeries (Fin h) ℚ_[p]) (d : Fin h →₀ ℕ) :
    coeff d (degreeCorrection p n r) =
      if d.degree = n + 1 then (1 - (p : ℚ_[p]) ^ n)⁻¹ * coeff d r else 0 := rfl

variable (p) in
theorem mulPEquationSolvable_holds : mulPEquationSolvable p := by
  intro h b hb0 hb1
  classical
  set bQ : MvPowerSeries (Fin h) ℚ_[p] := map PadicInt.Coe.ringHom b with hbQ
  have hq0 : constantCoeff bQ = 0 := by
    rw [hbQ, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hb0, map_zero]
  have hq1 : ∀ i, coeff (Finsupp.single i 1) bQ = 0 := by
    intro i
    rw [hbQ, coeff_map, hb1 i, map_zero]
  set S := twistedEquationApprox p bQ with hS
  set Res : ℕ → MvPowerSeries (Fin h) ℚ_[p] :=
    fun n => bQ - (S n - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] (S n)) with hRes
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℕ) < p := (Fact.out : p.Prime).one_lt
  have hSsucc : ∀ n, S (n + 1) = S n + degreeCorrection p n (Res n) := fun n => rfl
  have hRall : ∀ n, Res (n + 1) = Res n - (degreeCorrection p n (Res n) -
      C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] (degreeCorrection p n (Res n))) := by
    intro n
    simp only [hRes, hSsucc, mulPPullback_add]
    ring
  have hR0 : Res 0 = bQ := by
    simp only [hRes, hS, twistedEquationApprox, mulPPullback_zero, mul_zero, sub_zero]
  have hS0 : S 0 = 0 := rfl
  clear_value Res S
  have hinv : ∀ n, ∀ d : Fin h →₀ ℕ, d.degree ≤ n → coeff d (Res n) = 0 := by
    intro n
    induction n with
    | zero =>
      intro d hd
      have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      subst this
      rw [hR0, coeff_zero_eq_constantCoeff_apply, hq0]
    | succ n ih =>
      intro d hd
      set H := degreeCorrection p n (Res n) with hH
      have hHlow : ∀ d' : Fin h →₀ ℕ, d'.degree < n + 1 → coeff d' H = 0 := by
        intro d' hd'
        rw [hH, coeff_degreeCorrection, if_neg (by omega)]
      have hR : Res (n + 1) = Res n - (H - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] H) := hRall n
      rw [hR, map_sub, map_sub, coeff_C_mul]
      rcases Nat.lt_or_ge d.degree (n + 1) with hlt | hge
      · rw [ih d (by omega), hHlow d hlt, coeff_mulPPullback_eq_zero_of_degree_lt H (n + 1) hHlow d hlt]
        ring
      · have hdeg : d.degree = n + 1 := by omega
        rw [coeff_mulPPullback_lowest_degree H (n + 1) hHlow d hdeg, hH, coeff_degreeCorrection, if_pos hdeg]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          obtain ⟨i, rfl⟩ := exists_eq_single_of_degree_eq_one₂ hdeg
          have : coeff (Finsupp.single i 1) (Res 0) = 0 := by
            rw [hR0]
            exact hq1 i
          rw [this]
          ring
        · have hne : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ n ≠ 0 := by
            intro h0
            have h1 : ((p ^ n : ℕ) : ℚ_[p]) = 1 := by
              rw [Nat.cast_pow]; linear_combination -h0
            have h2 : p ^ n = 1 := by exact_mod_cast h1
            have : 1 < p ^ n := Nat.one_lt_pow (by omega) hp1
            omega
          field_simp
          ring
  have hstab : ∀ d : Fin h →₀ ℕ, ∀ m, d.degree ≤ m → coeff d (S m) = coeff d (S d.degree) := by
    intro d m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hSsucc, map_add, coeff_degreeCorrection, if_neg (by omega), add_zero, ih]
  set F : MvPowerSeries (Fin h) ℚ_[p] := fun d => coeff d (S d.degree) with hF
  have hcoeffF : ∀ d, coeff d F = coeff d (S d.degree) := fun d => rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcoeffF]
    simp [hS0]
  · intro i
    have hdeg : (Finsupp.single i 1 : Fin h →₀ ℕ).degree = 1 := by simp
    rw [hcoeffF, hdeg, hSsucc, map_add, hS0, map_zero, zero_add, coeff_degreeCorrection, if_pos hdeg]
    simp
  · ext d
    set N := d.degree with hN
    have hdiff : ∀ d' : Fin h →₀ ℕ, d'.degree < N + 1 → coeff d' (F - S N) = 0 := by
      intro d' hd'
      rw [map_sub, hcoeffF, hstab d' N (by omega), sub_self]
    have hsplit : F - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] F =
        (S N - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] (S N)) +
        ((F - S N) - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] (F - S N)) := by
      rw [mulPPullback_sub]
      ring
    rw [hsplit, map_add, map_sub (coeff d) (F - S N), coeff_C_mul,
      hdiff d (by omega), coeff_mulPPullback_eq_zero_of_degree_lt _ (N + 1) hdiff d (by omega)]
    have := hinv N d le_rfl
    rw [hRes] at this
    simp only [map_sub] at this
    rw [map_sub]
    simp only [mul_zero, sub_zero, add_zero]
    linear_combination -this
end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
