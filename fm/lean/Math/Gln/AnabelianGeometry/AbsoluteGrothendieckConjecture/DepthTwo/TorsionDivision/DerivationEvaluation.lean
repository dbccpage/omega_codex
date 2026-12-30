import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.PolynomialBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.FourierInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def monomialEraseCoord {h : ℕ} (i : Fin h) (E : Fin h → ℕ) (x : Fin h → ℂ_[p]) : ℂ_[p] :=
  ∏ m ∈ Finset.univ.erase i, x m ^ E m

theorem prod_pow_eq_mul_monomialEraseCoord {h : ℕ} (i : Fin h) (E : Fin h → ℕ) (x : Fin h → ℂ_[p]) :
    ∏ m, x m ^ E m = x i ^ E i * monomialEraseCoord p i E x :=
  (Finset.mul_prod_erase Finset.univ (fun m => x m ^ E m) (Finset.mem_univ i)).symm

theorem monomialEraseCoord_congr {h : ℕ} (i : Fin h) {E E' : Fin h → ℕ} {x x' : Fin h → ℂ_[p]}
    (hE : ∀ m, m ≠ i → E m = E' m) (hx : ∀ m, m ≠ i → x m = x' m) :
    monomialEraseCoord p i E x = monomialEraseCoord p i E' x' :=
  Finset.prod_congr rfl fun m hm => by
    have := (Finset.mem_erase.1 hm).1
    rw [hE m this, hx m this]

theorem monomialEraseCoord_norm {h : ℕ} (i : Fin h) (E : Fin h → ℕ) {x : Fin h → ℂ_[p]} {ρ : ℝ}
    (hx : ∀ m, ‖x m‖ ≤ ρ) : ‖monomialEraseCoord p i E x‖ ≤ ∏ m ∈ Finset.univ.erase i, ρ ^ E m := by
  unfold monomialEraseCoord
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx m) _

theorem prod_pow_eq_mul_prod_erase {h : ℕ} (i : Fin h) (E : Fin h → ℕ) (ρ : ℝ) :
    ∏ m, ρ ^ E m = ρ ^ E i * ∏ m ∈ Finset.univ.erase i, ρ ^ E m :=
  (Finset.mul_prod_erase Finset.univ (fun m => ρ ^ E m) (Finset.mem_univ i)).symm

theorem finsupp_prod_const_pow_eq_prod {h : ℕ} (ρ : ℝ) (M : Fin h →₀ ℕ) :
    M.prod ((fun _ : Fin h => ρ) · ^ ·) = ∏ m, ρ ^ M m :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem wt_tendsto {h : ℕ} {ρ : ℝ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    Tendsto (fun M : Fin h →₀ ℕ => ‖coeff M f‖ * ∏ m, ρ ^ M m) cofinite (𝓝 0) := by
  have hR : IsRestricted (fun _ : Fin h => ρ) f := hf
  unfold IsRestricted at hR
  simpa only [finsupp_prod_const_pow_eq_prod] using hR

theorem summable_of_norm_le_tateAlgebra_coeff {h : ℕ} {ρ : ℝ} (K : ℝ) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) {u : (Fin h →₀ ℕ) → ℂ_[p]}
    (hu : ∀ M, ‖u M‖ ≤ K * (‖coeff M f‖ * ∏ m, ρ ^ M m)) : Summable u := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hu ?_
  simpa using (wt_tendsto p hf).const_mul K

theorem norm_coeff_mul_prod_le_gaussNorm {h : ℕ} {ρ : ℝ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (M : Fin h →₀ ℕ) :
    ‖coeff M f‖ * ∏ m, ρ ^ M m ≤ polyradiusGaussNorm (fun _ => ρ) f := by
  have hR : IsRestricted (fun _ : Fin h => ρ) f := hf
  have hbdd : HasGaussNorm (fun x : ℂ_[p] => ‖x‖) (fun _ : Fin h => ρ) f :=
    hR.bddAbove_range_of_cofinite
  rw [← finsupp_prod_const_pow_eq_prod]
  exact le_gaussNorm _ _ f hbdd M

theorem tate_X {h : ℕ} (ρ : ℝ) (i : Fin h) :
    (X i : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
  isRestricted_monomial _ _ _

theorem wt_add_single {h : ℕ} (ρ : ℝ) (i : Fin h) (M : Fin h →₀ ℕ) :
    ∏ m, ρ ^ (M + Finsupp.single i 1 : Fin h →₀ ℕ) m = (∏ m, ρ ^ M m) * ρ := by
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun m _ hm => by simp [Finsupp.single_apply, Ne.symm hm])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, pow_one]

theorem tate_d {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin h) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) : powerSeriesPartialDeriv i f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ := by
  show IsRestricted _ _
  unfold IsRestricted
  simp only [finsupp_prod_const_pow_eq_prod]
  have ht := ((wt_tendsto p hf).comp
    (add_left_injective (Finsupp.single i 1)).tendsto_cofinite).const_mul ρ⁻¹
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => by positivity) (fun M => ?_) ht
  simp only [Function.comp_apply, wt_add_single]
  rw [powerSeriesPartialDeriv, coeff_pderiv, norm_mul]
  have h1 : ‖((M i : ℂ_[p]) + 1)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[p] (M i + 1)
  have h2 : 0 ≤ ∏ m, ρ ^ M m := by positivity
  calc ‖coeff (M + Finsupp.single i 1) f‖ * ‖((M i : ℂ_[p]) + 1)‖ * ∏ m, ρ ^ M m
      ≤ ‖coeff (M + Finsupp.single i 1) f‖ * 1 * ∏ m, ρ ^ M m := by gcongr
    _ = ρ⁻¹ * (‖coeff (M + Finsupp.single i 1) f‖ * ((∏ m, ρ ^ M m) * ρ)) := by
        field_simp

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
