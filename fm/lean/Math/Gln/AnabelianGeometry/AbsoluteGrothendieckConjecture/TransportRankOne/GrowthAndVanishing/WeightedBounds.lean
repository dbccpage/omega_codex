import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.HigherOrderDivision.Main

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def hasWeightedCoeffBound₂ (r c : ℝ) (f : padicComplexPowerSeries p h) : Prop := ∀ I : Fin h →₀ ℕ, ‖coeff I f‖ * ∏ m, r ^ I m ≤ c

theorem prod_radius_pow_pos {r : ℝ} (hr : 0 < r) (I : Fin h →₀ ℕ) : 0 < ∏ m, r ^ I m :=
  Finset.prod_pos fun _ _ => pow_pos hr _

theorem hasWeightedCoeffBound_nonneg {r c : ℝ} (hr : 0 < r) {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) : 0 ≤ c :=
  le_trans (mul_nonneg (norm_nonneg _) (prod_radius_pow_pos hr 0).le) (hf 0)

theorem hasWeightedCoeffBound_of_le {r c c' : ℝ} {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) (hc : c ≤ c') : hasWeightedCoeffBound₂ r c' f :=
  fun I => (hf I).trans hc

theorem hasWeightedCoeffBound_iff {r c : ℝ} (hr : 0 < r) {f : padicComplexPowerSeries p h} :
    hasWeightedCoeffBound₂ r c f ↔ ∀ I : Fin h →₀ ℕ, ‖coeff I f‖ ≤ c / ∏ m, r ^ I m :=
  forall_congr' fun I => (le_div_iff₀ (prod_radius_pow_pos hr I)).symm

theorem hasWeightedCoeffBound_add {r c : ℝ} (hr : 0 < r) {f g : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) (hg : hasWeightedCoeffBound₂ r c g) :
    hasWeightedCoeffBound₂ r c (f + g) := by
  rw [hasWeightedCoeffBound_iff hr] at hf hg ⊢
  intro I
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

theorem hasWeightedCoeffBound_neg {r c : ℝ} {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) : hasWeightedCoeffBound₂ r c (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

theorem hasWeightedCoeffBound_sub {r c : ℝ} (hr : 0 < r) {f g : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) (hg : hasWeightedCoeffBound₂ r c g) :
    hasWeightedCoeffBound₂ r c (f - g) := by
  rw [sub_eq_add_neg]; exact hasWeightedCoeffBound_add hr hf (hasWeightedCoeffBound_neg hg)

theorem hasWeightedCoeffBound_sum {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) {ι : Type} (s : Finset ι) {F : ι → padicComplexPowerSeries p h}
    (hF : ∀ t, hasWeightedCoeffBound₂ r c (F t)) : hasWeightedCoeffBound₂ r c (∑ t ∈ s, F t) :=
  Finset.sum_induction F (hasWeightedCoeffBound₂ r c) (fun _ _ => hasWeightedCoeffBound_add hr) (fun I => by simpa using hc) fun t _ => hF t

theorem hasWeightedCoeffBound_mul {r c c' : ℝ} (hr : 0 < r) {f g : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) (hg : hasWeightedCoeffBound₂ r c' g) :
    hasWeightedCoeffBound₂ r (c * c') (f * g) := by
  classical
  have hc := hasWeightedCoeffBound_nonneg hr hf
  have hc' := hasWeightedCoeffBound_nonneg hr hg
  rw [hasWeightedCoeffBound_iff hr]
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hc hc') (prod_radius_pow_pos hr I).le) fun x hx => ?_
  rw [le_div_iff₀ (prod_radius_pow_pos hr I), norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (mul_nonneg (norm_nonneg _) (prod_radius_pow_pos hr _).le) hc

theorem W_C (r : ℝ) (a : ℂ_[p]) : hasWeightedCoeffBound₂ r ‖a‖ (C a : padicComplexPowerSeries p h) := by
  classical
  intro I
  rw [coeff_C]
  split_ifs with hI
  · simp [hI]
  · simp

theorem hasWeightedCoeffBound_one (r : ℝ) : hasWeightedCoeffBound₂ r 1 (1 : padicComplexPowerSeries p h) := by
  simpa using W_C (h := h) r (1 : ℂ_[p])

theorem hasWeightedCoeffBound_pow {r c : ℝ} (hr : 0 < r) {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) (n : ℕ) :
    hasWeightedCoeffBound₂ r (c ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using hasWeightedCoeffBound_one r
  | succ n ih => rw [pow_succ, pow_succ]; exact hasWeightedCoeffBound_mul hr ih hf

theorem hasWeightedCoeffBound_prod {r : ℝ} (hr : 0 < r) {ι : Type} (s : Finset ι) {c : ι → ℝ} {F : ι → padicComplexPowerSeries p h}
    (hF : ∀ t, hasWeightedCoeffBound₂ r (c t) (F t)) : hasWeightedCoeffBound₂ r (∏ t ∈ s, c t) (∏ t ∈ s, F t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightedCoeffBound_one r
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact hasWeightedCoeffBound_mul hr (hF a) ih

theorem W_rad {r r' c : ℝ} (hr : 0 < r) (hrr : r ≤ r') {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r' c f) :
    hasWeightedCoeffBound₂ r c f := fun I =>
  le_trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (pow_pos hr _).le) fun _ _ => pow_le_pow_left₀ hr.le hrr _)
    (norm_nonneg _)) (hf I)

theorem hasWeightedCoeffBound_radius_one_iff {c : ℝ} {f : padicComplexPowerSeries p h} : hasWeightedCoeffBound₂ 1 c f ↔ ∀ I, ‖coeff I f‖ ≤ c := by
  simp [hasWeightedCoeffBound₂]

theorem hasWeightedCoeffBound_X (i : Fin h) : hasWeightedCoeffBound₂ 1 1 (X i : padicComplexPowerSeries p h) := by
  classical
  rw [hasWeightedCoeffBound_radius_one_iff]
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem norm_eval_le_of_hasWeightedCoeffBound {r c : ℝ} (hr : 0 < r) {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ r c f) {z : Fin h → ℂ_[p]}
    (hz : ∀ m, ‖z m‖ ≤ r) : ‖evalCpPowerSeries p z f‖ ≤ c := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (hasWeightedCoeffBound_nonneg hr hf) fun I => ?_
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hf I)
  rw [← finsupp_prod_const_pow_eq_prod]
  exact norm_monomial_le_finsupp_prod p hz I

theorem Hd_of_weightedBound_one {c : ℝ} {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ 1 c f) : ConvergesOnOpenPolydisc₂ p f := by
  intro r hr
  have hc := hasWeightedCoeffBound_nonneg one_pos hf
  rw [hasWeightedCoeffBound_radius_one_iff] at hf
  show MvPowerSeries.IsRestricted _ _
  have ht := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := h) (rh := fun _ => r) (fun _ => ⟨rs_pos hr, hr.2.1⟩)
  have ht2 := ht.const_mul c
  rw [mul_zero] at ht2
  have h0 : ∀ I : Fin h →₀ ℕ, 0 ≤ I.prod ((fun _ : Fin h => r) · ^ ·) := fun I => by
    rw [finsupp_prod_const_pow_eq_prod]; exact (prod_radius_pow_pos (rs_pos hr) I).le
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (h0 I))
    (fun I => mul_le_mul_of_nonneg_right (hf I) (h0 I)) ht2

end
end AbsoluteGrothendieck.TransportRankOne.Div
