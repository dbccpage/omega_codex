import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem polyradiusGaussNorm_add_le_max {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) {f h : MvPowerSeries (Fin g) C'}
    (hf : MvPowerSeries.IsRestricted rh f) (hh : MvPowerSeries.IsRestricted rh h) :
    polyradiusGaussNorm rh (f + h) ≤ max (polyradiusGaussNorm rh f) (polyradiusGaussNorm rh h) :=
  MvPowerSeries.gaussNorm_add_le_max _ rh f h (fun i => (hrh i).le) (fun a => norm_nonneg a)
    IsUltrametricDist.isNonarchimedean_norm (hasGaussNorm_of_isRestricted₂ hf) (hasGaussNorm_of_isRestricted₂ hh)

theorem polyradiusGaussNorm_eq_zero_iff {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {f : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f) :
    polyradiusGaussNorm rh f = 0 ↔ f = 0 :=
  MvPowerSeries.gaussNorm_eq_zero_iff _ rh f norm_zero (fun a => norm_nonneg a)
    (fun _ hx => norm_eq_zero.mp hx) hrh (hasGaussNorm_of_isRestricted₂ hf)

theorem polyradiusGaussNorm_C (rh : Fin g → ℝ) (a : C') :
    polyradiusGaussNorm rh (MvPowerSeries.C a : MvPowerSeries (Fin g) C') = ‖a‖ := by
  classical
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le (norm_nonneg a) fun t => ?_) ?_
  · rw [MvPowerSeries.coeff_C]
    split_ifs with ht
    · subst ht; simp
    · simp
  · have := norm_coeff_mul_le_polyradiusGaussNorm (MvPowerSeries.isRestricted_C rh a) 0
    simpa using this

theorem polyradiusGaussNorm_X {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) :
    polyradiusGaussNorm rh (MvPowerSeries.X i : MvPowerSeries (Fin g) C') = rh i := by
  classical
  have hX : MvPowerSeries.IsRestricted rh (MvPowerSeries.X i : MvPowerSeries (Fin g) C') := by
    rw [MvPowerSeries.X_def]; exact MvPowerSeries.isRestricted_monomial rh _ _
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le (hrh i).le fun t => ?_) ?_
  · rw [MvPowerSeries.coeff_X]
    split_ifs with ht
    · subst ht; simp [Finsupp.prod_single_index]
    · simp [(hrh i).le]
  · have := norm_coeff_mul_le_polyradiusGaussNorm hX (Finsupp.single i 1)
    simpa [MvPowerSeries.coeff_X, Finsupp.prod_single_index] using this

theorem tateGaussNormBasic_thm : tateGaussNormBasic C' g := by
  intro rh hrh
  refine ⟨fun f hf => ⟨polyradiusGaussNorm_nonneg rh f, polyradiusGaussNorm_eq_zero_iff hrh hf⟩,
    fun f hf h hh => polyradiusGaussNorm_add_le_max hrh hf hh, fun a => polyradiusGaussNorm_C rh a,
    fun i => polyradiusGaussNorm_X hrh i⟩

theorem tateGaussNormMul_thm : tateGaussNormMul C' g :=
  fun _ hrh _ hf _ hh => polyradiusGaussNorm_mul hrh hf hh

theorem gaussNorm_deriv_weight {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (f : MvPowerSeries (Fin g) C') (t : Fin g →₀ ℕ) :
    ‖coeff t (powerSeriesPartialDeriv i f)‖ * t.prod (rh · ^ ·) ≤
      ‖coeff (t + Finsupp.single i 1) f‖ * (t + Finsupp.single i 1).prod (rh · ^ ·) / rh i := by
  have hri := hrh i
  rw [polyradius_prod_pow_add₂, Finsupp.prod_single_index (by simp), pow_one]
  rw [show ‖coeff (t + Finsupp.single i 1) f‖ * (t.prod (rh · ^ ·) * rh i) / rh i =
      ‖coeff (t + Finsupp.single i 1) f‖ * t.prod (rh · ^ ·) by field_simp]
  simp only [powerSeriesPartialDeriv, MvPowerSeries.coeff_pderiv, norm_mul]
  have hn : ‖((t i : C') + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one C' (t i + 1)
    simpa using this
  have hp := (polyradius_prod_pow_pos₂ hrh t).le
  calc ‖coeff (t + Finsupp.single i 1) f‖ * ‖((t i : C') + 1)‖ * t.prod (rh · ^ ·)
      ≤ ‖coeff (t + Finsupp.single i 1) f‖ * 1 * t.prod (rh · ^ ·) := by gcongr
    _ = _ := by ring

theorem isRestricted_powerSeriesPartialDeriv {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    {f : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f) :
    MvPowerSeries.IsRestricted rh (powerSeriesPartialDeriv i f) := by
  have hlim : Tendsto (fun t : Fin g →₀ ℕ => ‖coeff (t + Finsupp.single i 1) f‖ *
      (t + Finsupp.single i 1).prod (rh · ^ ·) / rh i) cofinite (nhds 0) := by
    have h1 := hf.comp (add_left_injective (Finsupp.single i 1)).tendsto_cofinite
    simpa using h1.div_const (rh i)
  exact squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hrh t).le)
    (gaussNorm_deriv_weight hrh i f) hlim

theorem polyradiusGaussNorm_powerSeriesPartialDeriv_le {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    {f : MvPowerSeries (Fin g) C'} (hf : MvPowerSeries.IsRestricted rh f) :
    polyradiusGaussNorm rh (powerSeriesPartialDeriv i f) ≤ polyradiusGaussNorm rh f / rh i :=
  polyradiusGaussNorm_le_of_forall_le (div_nonneg (polyradiusGaussNorm_nonneg rh f) (hrh i).le) fun t =>
    (gaussNorm_deriv_weight hrh i f t).trans
      (div_le_div_of_nonneg_right (norm_coeff_mul_le_polyradiusGaussNorm hf _) (hrh i).le)

theorem tateDerivBound_thm : tateDerivBound C' g :=
  fun _ hrh i _ hf => ⟨isRestricted_powerSeriesPartialDeriv hrh i hf, polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i hf⟩

theorem radPow_mono {rh rh' : Fin g → ℝ} (h0 : ∀ i, 0 < rh' i) (hle : ∀ i, rh' i ≤ rh i)
    (t : Fin g →₀ ℕ) : t.prod (rh' · ^ ·) ≤ t.prod (rh · ^ ·) :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h0 i).le _)
    (fun i _ => pow_le_pow_left₀ (h0 i).le (hle i) _)

theorem tateRestrictionBound_thm : tateRestrictionBound C' g := by
  intro rh rh' h0 hle
  have hw : ∀ (f : MvPowerSeries (Fin g) C') t,
      ‖coeff t f‖ * t.prod (rh' · ^ ·) ≤ ‖coeff t f‖ * t.prod (rh · ^ ·) := fun f t =>
    mul_le_mul_of_nonneg_left (radPow_mono h0 hle t) (norm_nonneg _)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · exact squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ h0 t).le)
      (hw f) hf
  · exact polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg rh f) fun t => (hw f t).trans (norm_coeff_mul_le_polyradiusGaussNorm hf t)

theorem openPolydiscDerivStable_thm : openPolydiscDerivStable C' g := by
  intro i f hf
  rw [openPolydiscFunctions, Subring.mem_iInf] at hf ⊢
  intro rh
  exact isRestricted_powerSeriesPartialDeriv (fun j => (rh.2 j).1) i (hf rh)


def tateGaussValuation (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    Valuation (polyradiusTateAlgebra C' g rh) NNReal where
  toFun x := ⟨polyradiusGaussNorm rh (x : MvPowerSeries (Fin g) C'), polyradiusGaussNorm_nonneg rh _⟩
  map_zero' := NNReal.eq (by
    show polyradiusGaussNorm rh ((0 : polyradiusTateAlgebra C' g rh) : MvPowerSeries (Fin g) C') = (0 : ℝ)
    simp [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero])
  map_one' := NNReal.eq (by
    show polyradiusGaussNorm rh ((1 : polyradiusTateAlgebra C' g rh) : MvPowerSeries (Fin g) C') = (1 : ℝ)
    have := polyradiusGaussNorm_C (g := g) rh (1 : C')
    rw [map_one] at this
    simpa using this)
  map_mul' x y := by
    ext; exact polyradiusGaussNorm_mul hrh x.2 y.2
  map_add_le_max' x y := by
    change polyradiusGaussNorm rh ((x : MvPowerSeries (Fin g) C') + (y : MvPowerSeries (Fin g) C')) ≤
      max (polyradiusGaussNorm rh (x : MvPowerSeries (Fin g) C')) (polyradiusGaussNorm rh (y : MvPowerSeries (Fin g) C'))
    exact polyradiusGaussNorm_add_le_max hrh x.2 y.2

theorem tateGaussValuation_apply {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (x : polyradiusTateAlgebra C' g rh) :
    ((tateGaussValuation C' hrh x : NNReal) : ℝ) = polyradiusGaussNorm rh (x : MvPowerSeries (Fin g) C') := rfl

theorem tateGaussValuation_primeCompl {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    nonZeroDivisors (polyradiusTateAlgebra C' g rh) ≤ (tateGaussValuation C' hrh).supp.primeCompl := by
  intro s hs
  change s ∉ (tateGaussValuation C' hrh).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  have h1 : polyradiusGaussNorm rh (s : MvPowerSeries (Fin g) C') = 0 := by
    rw [← tateGaussValuation_apply hrh, h0]; rfl
  have h2 : (s : MvPowerSeries (Fin g) C') = 0 := (polyradiusGaussNorm_eq_zero_iff hrh s.2).mp h1
  exact nonZeroDivisors.ne_zero hs (Subtype.ext h2)

def fracGaussValuation (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    Valuation (FractionRing (polyradiusTateAlgebra C' g rh)) NNReal :=
  (tateGaussValuation C' hrh).extendToLocalization (tateGaussValuation_primeCompl hrh) _

def fracGaussAbsoluteValue (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    AbsoluteValue (FractionRing (polyradiusTateAlgebra C' g rh)) ℝ where
  toFun x := (fracGaussValuation C' hrh x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (fracGaussValuation C' hrh x).2
  eq_zero' x := by
    rw [NNReal.coe_eq_zero]; exact Valuation.zero_iff _
  add_le' x y := by
    have h := (fracGaussValuation C' hrh).map_add x y
    have h' : (fracGaussValuation C' hrh (x + y) : ℝ) ≤ max (fracGaussValuation C' hrh x : ℝ) (fracGaussValuation C' hrh y : ℝ) := by
      exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (fracGaussValuation C' hrh x).2 (fracGaussValuation C' hrh y).2)

theorem tateGaussAbsoluteValue_thm : tateGaussAbsoluteValue C' g := by
  intro rh hrh
  have : IsDomain (MvPowerSeries (Fin g) C') := NoZeroDivisors.to_isDomain _
  refine ⟨inferInstance, fracGaussAbsoluteValue C' hrh, fun x y => ?_, fun f => ?_⟩
  · have h := (fracGaussValuation C' hrh).map_add x y
    change (fracGaussValuation C' hrh (x + y) : ℝ) ≤ max (fracGaussValuation C' hrh x : ℝ) (fracGaussValuation C' hrh y : ℝ)
    exact_mod_cast h
  · change (fracGaussValuation C' hrh (algebraMap _ _ f) : ℝ) = _
    rw [fracGaussValuation, Valuation.extendToLocalization_apply_map_apply]
    rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
