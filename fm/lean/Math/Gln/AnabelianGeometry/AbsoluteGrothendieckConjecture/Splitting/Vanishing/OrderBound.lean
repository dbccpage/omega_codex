import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.EigenvalueSumOfWeights
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.CharacterBasisValues

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
open AbsoluteGrothendieck.DeterminantFactorization (Tor)
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}

theorem exists_coeff_ne_zero_norm_max {g : padicIntMvPowerSeries p h} (hg : g ≠ 0) :
    ∃ I : Fin h →₀ ℕ, coeff I g ≠ 0 ∧ ∀ J, ‖coeff J g‖ ≤ ‖coeff I g‖ := by
  classical
  have hex : ∃ d : ℕ, ∃ I : Fin h →₀ ℕ, coeff I g ≠ 0 ∧ (coeff I g).valuation = d := by
    by_contra hc
    push Not at hc
    exact hg (MvPowerSeries.ext fun I => by by_contra h0; exact hc _ I (by simpa using h0) rfl)
  obtain ⟨I, hI0, hI⟩ := Nat.find_spec hex
  refine ⟨I, hI0, fun J => ?_⟩
  by_cases hJ : coeff J g = 0
  · rw [hJ, norm_zero]; exact norm_nonneg _
  have := Nat.find_min' hex ⟨J, hJ, rfl⟩
  rw [PadicInt.norm_eq_zpow_neg_valuation hJ, PadicInt.norm_eq_zpow_neg_valuation hI0]
  refine zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) ?_
  omega

theorem norm_choose_mul_sub_one_pow_mul_pow_le {z : ℂ_[p]} {r : ℝ} (h1 : ‖z‖ = 1) (hr : ‖z - 1‖ ≤ r) (a b : ℕ) :
    ‖((a.choose b : ℕ) : ℂ_[p]) * (z - 1) ^ (a - b) * z ^ b‖ ≤ r ^ (a - b) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, h1, one_pow, mul_one]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hr _)

theorem coeff_shift_ne_zero_of_norm_max {g : padicIntMvPowerSeries p h} {I : Fin h →₀ ℕ} (hI0 : coeff I g ≠ 0) (hI : ∀ J, ‖coeff J g‖ ≤ ‖coeff I g‖)
    {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : coeff I (shift p ζ (zA p g)) ≠ 0 := by
  classical
  obtain ⟨r, hr, -, hle⟩ := AbsoluteGrothendieck.TransportRankOne.Res.exists_admissibleRadius_of_torsionPoint (p := p) (ζ := ζ) hζ (s := 0) one_pos
  have hr0 := AbsoluteGrothendieck.TransportRankOne.Res.rs_pos hr
  have hr1 : r < 1 := hr.2.1
  have hn := AbsoluteGrothendieck.TransportRankOne.Res.norm_torsionPoint_eq_one (p := p) (ζ := ζ) hζ
  set t : (Fin h →₀ ℕ) → ℂ_[p] := fun J => coeff J (zA p g) *
    ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * (ζ i - 1) ^ (J i - I i) * ζ i ^ I i with ht
  have hb : ∀ J, ‖t J‖ ≤ ‖coeff J (zA p g)‖ * ∏ i, r ^ (J i - I i) := fun J => by
    rw [ht, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => norm_choose_mul_sub_one_pow_mul_pow_le (hn i) (hle i) _ _) (norm_nonneg _)
  have hs : Summable t := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have hR : IsRestricted (fun _ : Fin h => r) (zA p g) := zA_mem_H g r hr
    have h2 := hR.mul_const (∏ i, (r ^ I i)⁻¹)
    rw [zero_mul] at h2
    refine squeeze_zero_norm (fun J => (hb J).trans ?_) h2
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_) (norm_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hz : ∀ J, ‖coeff J (zA p g)‖ = ‖coeff J g‖ := fun J => by rw [coeff_map, norm_zc_eq_norm₂]
  have hM : 0 < ‖coeff I g‖ := norm_pos_iff.2 hI0
  have hrest : ‖∑' J, if J = I then 0 else t J‖ ≤ ‖coeff I g‖ * r := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun J => ?_
    split_ifs with hJ
    · rw [norm_zero]; positivity
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hJ
    rcases lt_or_gt_of_ne hi with h3 | h3
    · have : t J = 0 := by
        rw [ht]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [Nat.choose_eq_zero_of_lt h3]; simp))
      rw [this, norm_zero]; positivity
    · refine (hb J).trans (mul_le_mul (hz J ▸ hI J) ?_ (by positivity) hM.le)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine (mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun _ _ => by positivity)
        fun j _ => pow_le_one₀ hr0.le hr1.le)).trans ?_
      exact pow_le_of_le_one hr0.le hr1.le (by omega)
  have hmain : ‖t I‖ = ‖coeff I g‖ := by
    rw [ht, norm_mul, hz, norm_prod]
    simp [hn]
  intro h0
  have e : ∑' J, t J = 0 := h0
  rw [hs.tsum_eq_add_tsum_ite I] at e
  rw [← neg_eq_of_add_eq_zero_right e, norm_neg, hmain] at hrest
  nlinarith

theorem values_at_torsion_points_bounded_nat {N : Matrix (Fin h) (Fin h) ℂ_[p]} {c : Fin h → Fin h → ℂ_[p]} {w : Fin h → ℕ}
    (hc : LinearIndependent ℂ_[p] c) (hN : ∀ l, N.mulVec (c l) = (w l : ℂ_[p]) • c l) {g : padicIntMvPowerSeries p h}
    {a : padicComplexPowerSeries p h} (hg : g ≠ 0) (hE : LogarithmicVectorField p N (zA p g) = a * zA p g) (ha : a ∈ openDiscConvergentSubring p h) :
    ∃ D : ℕ, ∀ ζ, Tor p ζ → ∃ γ : ℕ, γ ≤ D ∧ evA p ζ a = γ := by
  obtain ⟨I, hI0, hI⟩ := exists_coeff_ne_zero_norm_max hg
  refine ⟨I.degree * ∑ l, w l, fun ζ hζ => ?_⟩
  have h1 := congrArg (shift p ζ) hE
  rw [shift_discEuler_comm N hζ (zA_mem_H g), shift_mul_of_mem_openDisc hζ ha (zA_mem_H g)] at h1
  exact constantCoeff_eigenvalue_eq_nat_le_sum_weights hc hN h1 fun hv => coeff_shift_ne_zero_of_norm_max hI0 hI hζ (hv I (Nat.lt_succ_self _))

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
