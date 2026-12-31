import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Lemmas

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def multiplicativePartialDeriv (i : Fin h) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := (1 + X i) * pderiv (R := ℂ_[p]) i f

theorem finsupp_prod_pow_eq_prod_univ₂ (a : Fin h → ℂ_[p]) (n : Fin h →₀ ℕ) :
    (n.prod fun s m => a s ^ m) = ∏ i, a i ^ n i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem shift_eq_rescale_taylorSeriesAt₂ (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    shift p ζ f = rescale ζ (taylorSeriesAt (fun i => ζ i - 1) f) := by
  ext I
  rw [coeff_rescale, taylorSeriesAt_coeff, finsupp_prod_pow_eq_prod_univ₂]
  unfold taylorCoeffAt
  show (∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * (ζ i - 1) ^ (J i - I i) *
    ζ i ^ I i) = _
  rw [← tsum_mul_left]
  refine tsum_congr fun J => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem norm_eq_one_of_norm_sub_one_lt₄ {x : ℂ_[p]} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e : x = 1 + (x - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hx.ne'), norm_one]
  exact max_eq_left hx.le

theorem exists_admissibleRadius_ge {ζ : Fin h → ℂ_[p]} (hz : ∀ i, ‖ζ i - 1‖ < 1) {r0 : ℝ} (hr0 : r0 < 1) :
    ∃ r' ∈ admissibleNormRadii ℂ_[p] p, r0 ≤ r' ∧ ∀ i, ‖ζ i - 1‖ ≤ r' := by
  classical
  set m : NNReal := Finset.univ.sup fun i => ‖ζ i - 1‖₊ with hm
  have hm1 : m < 1 := by
    rw [hm, Finset.sup_lt_iff (by simp)]
    intro i _
    have := hz i
    rw [← coe_nnnorm] at this
    exact_mod_cast this
  have hm1' : (m : ℝ) < 1 := by exact_mod_cast hm1
  obtain ⟨r', hr', hle⟩ := AbsoluteGrothendieck.SenFunctionGaussPoints.U.a4_radius_above (p := p) (max_lt hr0 hm1')
  refine ⟨r', hr', (le_max_left _ _).trans hle, fun i => ?_⟩
  have h1 : ‖ζ i - 1‖₊ ≤ m := Finset.le_sup (f := fun i => ‖ζ i - 1‖₊) (Finset.mem_univ i)
  have h2 : ‖ζ i - 1‖ ≤ (m : ℝ) := by rw [← coe_nnnorm]; exact_mod_cast h1
  exact h2.trans ((le_max_right _ _).trans hle)

theorem rescale_mem_tateAlgebraEqualRadius₂ {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ‖ζ i‖ = 1) {r : ℝ} {G : padicComplexPowerSeries p h}
    (hG : G ∈ tateAlgebraEqualRadius ℂ_[p] h r) : rescale ζ G ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  have e : ∀ t, ‖coeff t (rescale ζ G)‖ = ‖coeff t G‖ := fun t => by
    rw [coeff_rescale, finsupp_prod_pow_eq_prod_univ₂, norm_mul, norm_prod]
    simp [norm_pow, hζ]
  refine mem_of_tend ?_
  simp_rw [e]
  exact tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hG

theorem pos_of_mem_admissibleNormRadii₂ {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) : 0 < r :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1

theorem shift_tate {ζ : Fin h → ℂ_[p]} (hz : ∀ i, ‖ζ i - 1‖ < 1) {f : padicComplexPowerSeries p h}
    (hf : ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    ∀ r ∈ admissibleNormRadii ℂ_[p] p, shift p ζ f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  intro r hr
  obtain ⟨r', hr', hrr, hzr⟩ := exists_admissibleRadius_ge hz hr.2.1
  rw [shift_eq_rescale_taylorSeriesAt₂]
  exact rescale_mem_tateAlgebraEqualRadius₂ (fun i => norm_eq_one_of_norm_sub_one_lt₄ (hz i))
    (AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.taylorSeriesAt_mem_and_gaussNorm_le (pos_of_mem_admissibleNormRadii₂ hr) hrr hzr (hf r' hr')).1

theorem th_tate (i : Fin h) {f : padicComplexPowerSeries p h} (hf : ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    ∀ r ∈ admissibleNormRadii ℂ_[p] p, multiplicativePartialDeriv i f ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun r hr =>
  mul_mem (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i)) (a_pderiv_mem (pos_of_mem_admissibleNormRadii₂ hr) (hf r hr) i)

end
end AbsoluteGrothendieck.W72.TorsionTranslation
