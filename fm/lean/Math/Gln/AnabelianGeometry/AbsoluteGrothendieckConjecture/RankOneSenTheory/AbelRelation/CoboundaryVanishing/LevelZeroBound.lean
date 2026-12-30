import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelInduction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Lev

variable {H : Subgroup (padicInertiaSubgroup p)} {g : padicInertiaSubgroup p → ℤ_[p]}
  (hadd : ∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) {γ : padicInertiaSubgroup p} (hγ : γ ∈ H) (hg : g γ = 1)
include hadd hγ hg

theorem exists_levelDisplacementBound_zero (hopen : IsOpen ((homLevelSubgroup hadd 1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))) :
    ∃ r0 : ℝ, 0 ≤ r0 ∧ r0 < 1 ∧ levelDisplacementBound H g γ 0 r0 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨M, hMfin, hMst, hMfix⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p (homLevelSubgroup hadd 1) hopen
  have hmem : ∀ x, isIntegralOverBase x → isFixedAtHomLevel H g 1 x → x ∈ M := by
    intro x hx hfx
    have hxM : IsIntegral M x := IsIntegral.tower_top hx
    refine AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.mem_of_minpoly_unique_root M x hxM fun z hz => ?_
    obtain ⟨σ, hσM, hσ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p M hMfin x z hxM hz
    rw [← hσ]
    exact (isFixedAtHomLevel_iff hadd).1 hfx σ (hMfix σ hσM)
  obtain ⟨vp, -, hvp0, hvp1, -, hKp, -⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).KPrimeExtensionsTotallyRamified M hMfin
  have hd : 0 < Module.finrank (completedMaxUnramified p) M := Module.finrank_pos
  have hdisc : ∀ z ∈ M, ‖z‖ < 1 → ‖z‖ ≤ ‖vp‖ := by
    intro z hzM hz1
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; exact hvp0.le
    obtain ⟨b, hbK, hb0, hb⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.normPowFinrankMemValueGroup_holds M hMfin z hzM hz0
    obtain ⟨k, hk⟩ := hKp b hbK hb0
    have hzk : ‖z‖ = ‖vp‖ ^ k := by
      have : ‖z‖ ^ Module.finrank (completedMaxUnramified p) M = (‖vp‖ ^ k) ^ Module.finrank (completedMaxUnramified p) M := by
        rw [hb, hk, mul_comm, zpow_mul, zpow_natCast]
      exact (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hd.ne').1 this
    rw [hzk] at hz1 ⊢
    have hk1 : 1 ≤ k := by
      by_contra hk'
      rw [not_le] at hk'
      have : 1 ≤ ‖vp‖ ^ k := one_le_zpow_of_nonpos₀ hvp0 hvp1.le (by omega)
      linarith
    calc ‖vp‖ ^ k ≤ ‖vp‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hvp0 hvp1.le hk1
      _ = ‖vp‖ := zpow_one _
  set s := ‖vp‖ with hs
  set s' := max s (p : ℝ)⁻¹ with hs'
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs'1 : s' < 1 := max_lt hvp1 hpinv
  have hs'0 : 0 ≤ s' := le_max_of_le_left hvp0.le
  refine ⟨s' ^ ((p : ℝ)⁻¹), Real.rpow_nonneg hs'0 _, Real.rpow_lt_one hs'0 hs'1 (by positivity),
    ?_⟩
  intro x hx hfx
  rw [pow_zero, pow_one]
  have hfx1 : isFixedAtHomLevel H g 1 x := hfx
  by_cases hx0 : x = 0
  · rw [hx0, inertia_smul_zero_padicComplex, sub_zero, norm_zero, mul_zero]
  have hxM := hmem x hx hfx1
  have hγxM : γ • x ∈ M := hMst γ x hxM
  set w := γ • x / x with hwdef
  have hwM : w ∈ M := div_mem hγxM hxM
  have hw1 : ‖w‖ = 1 := by
    rw [hwdef, norm_div, norm_inertia_smul_padicComplex, div_self (norm_ne_zero_iff.2 hx0)]
  have hwx : w * x = γ • x := div_mul_cancel₀ _ hx0
  have hprod : ∀ n : ℕ, (∏ k ∈ Finset.range n, (γ ^ k) • w) * x = (γ ^ n) • x := by
    intro n
    induction n with
    | zero => rw [Finset.prod_range_zero, one_mul, pow_zero, inertia_one_smul_padicComplex]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih, ← inertia_smul_mul_padicComplex, mul_comm x w, hwx,
        ← inertia_mul_smul_padicComplex, ← pow_succ]
  have hγp : (γ ^ p) • x = x :=
    hfx1 _ (H.pow_mem hγ p) (by rw [additiveHom_pow_eq_natCast_mul hadd hγ, hg, mul_one, pow_one])
  have hP1 : ∏ k ∈ Finset.range p, (γ ^ k) • w = 1 := by
    have := hprod p
    rw [hγp] at this
    exact mul_right_cancel₀ hx0 (this.trans (one_mul x).symm)
  obtain ⟨a, haK, ha⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.residueFieldApproximation_holds M hMfin w hwM hw1.le
  have haM : a ∈ M := M.algebraMap_mem (⟨a, haK⟩ : completedMaxUnramified p)
  have hwa : ‖w - a‖ ≤ s := hdisc _ (sub_mem hwM haM) ha
  have ha1 : ‖a‖ ≤ 1 := by
    have : a = w - (w - a) := by ring
    rw [this]
    exact padicComplex_norm_sub_le_of_le hw1.le ha.le
  have hpert : ∀ n : ℕ, ‖∏ k ∈ Finset.range n, (γ ^ k) • w - a ^ n‖ ≤ s := by
    intro n
    induction n with
    | zero => rw [Finset.prod_range_zero, pow_zero, sub_self, norm_zero]; exact hvp0.le
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have e : (∏ k ∈ Finset.range n, (γ ^ k) • w) * (γ ^ n) • w - a ^ n * a =
          (∏ k ∈ Finset.range n, (γ ^ k) • w - a ^ n) * (γ ^ n) • w + a ^ n * ((γ ^ n) • w - a) := by
        ring
      rw [e]
      refine padicComplex_norm_add_le_of_le₂ ?_ ?_
      · rw [norm_mul, norm_inertia_smul_padicComplex, hw1, mul_one]; exact ih
      · have h1 : (γ ^ n) • w - a = (γ ^ n) • (w - a) := by
          rw [inertia_smul_sub_padicComplex, inertia_smul_eq_of_mem_completedMaxUnramified _ haK]
        rw [norm_mul, norm_pow, h1, norm_inertia_smul_padicComplex]
        calc ‖a‖ ^ n * ‖w - a‖ ≤ 1 * s :=
              mul_le_mul (pow_le_one₀ (norm_nonneg _) ha1) hwa (norm_nonneg _) zero_le_one
          _ = s := one_mul s
  have hap : ‖1 - a ^ p‖ ≤ s := by rw [← hP1]; exact hpert p
  have ham : ‖a - 1‖ ≤ 1 := padicComplex_norm_sub_le_of_le ha1 (le_of_eq norm_one)
  have hsum : a ^ p = ∑ j ∈ Finset.range p, ((p.choose j : ℕ) : ℂ_[p]) * (a - 1) ^ j +
      (a - 1) ^ p := by
    have e : a ^ p = ((a - 1) + 1) ^ p := by ring
    rw [e, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
      mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have ham1 : ‖(a - 1) ^ p‖ ≤ s' := by
    have e : (a - 1) ^ p = (a ^ p - 1) -
        (∑ j ∈ Finset.range p, ((p.choose j : ℕ) : ℂ_[p]) * (a - 1) ^ j - (a - 1) ^ 0) := by
      rw [hsum, pow_zero]; ring
    rw [e]
    refine padicComplex_norm_sub_le_of_le ?_ ?_
    · rw [norm_sub_rev]; exact hap.trans (le_max_left _ _)
    · refine (norm_sum_choose_mul_sub_le (fun j => (a - 1) ^ j) 1 zero_le_one fun j => ?_).trans ?_
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ham
      · rw [mul_one]; exact le_max_right _ _
  have ha1' : ‖a - 1‖ ≤ s' ^ ((p : ℝ)⁻¹) := by
    have h2 : ‖a - 1‖ ^ p ≤ s' := by rw [← norm_pow]; exact ham1
    have := Real.rpow_le_rpow (pow_nonneg (norm_nonneg (a - 1)) p) h2
      (inv_nonneg.2 (Nat.cast_nonneg p))
    rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) hp0] at this
  have hss : s ≤ s' ^ ((p : ℝ)⁻¹) := (le_max_left _ _).trans
    (Real.self_le_rpow_of_le_one hs'0 hs'1.le (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)))
  have hw1' : ‖w - 1‖ ≤ s' ^ ((p : ℝ)⁻¹) := by
    have : w - 1 = (w - a) + (a - 1) := by ring
    rw [this]
    exact padicComplex_norm_add_le_of_le₂ (hwa.trans hss) ha1'
  calc ‖γ • x - x‖ = ‖(w - 1) * x‖ := by rw [sub_mul, hwx, one_mul]
    _ = ‖w - 1‖ * ‖x‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hw1' (norm_nonneg _)

end Lev

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
