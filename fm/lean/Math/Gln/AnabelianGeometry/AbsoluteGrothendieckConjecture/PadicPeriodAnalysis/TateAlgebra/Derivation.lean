import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem radPow_le_single {rh : Fin g → ℝ} (h0 : ∀ i, 0 < rh i) (h1 : ∀ i, rh i ≤ 1)
    (t : Fin g →₀ ℕ) (i : Fin g) : t.prod (rh · ^ ·) ≤ rh i ^ t i := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun j => pow_zero _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, rh j ^ t j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => pow_nonneg (h0 j).le _) (fun j _ => pow_le_one₀ (h0 j).le (h1 j))
  calc rh i ^ t i * ∏ j ∈ Finset.univ.erase i, rh j ^ t j ≤ rh i ^ t i * 1 :=
        mul_le_mul_of_nonneg_left this (pow_nonneg (h0 i).le _)
    _ = rh i ^ t i := mul_one _

theorem radPow_le_one {rh : Fin g → ℝ} (h0 : ∀ i, 0 < rh i) (h1 : ∀ i, rh i ≤ 1)
    (t : Fin g →₀ ℕ) : t.prod (rh · ^ ·) ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => pow_nonneg (h0 j).le _) (fun j _ => pow_le_one₀ (h0 j).le (h1 j))

theorem radPow_tendsto {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i ∧ rh i < 1) :
    Tendsto (fun t : Fin g →₀ ℕ => t.prod (rh · ^ ·)) cofinite (𝓝 0) := by
  have h0 : ∀ i, 0 < rh i := fun i => (hrh i).1
  have h1 : ∀ i, rh i ≤ 1 := fun i => (hrh i).2.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ n in atTop, ∀ i, rh i ^ n < ε := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 i).le (hrh i).2).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := hev.exists
  have hfin : {t : Fin g →₀ ℕ | ∀ i, t i < N}.Finite := by
    have hpi : (Set.univ.pi fun _ : Fin g => Set.Iio N).Finite :=
      Set.Finite.pi fun _ => Set.finite_Iio N
    refine (hpi.preimage (f := fun t : Fin g →₀ ℕ => (t : Fin g → ℕ))
      (DFunLike.coe_injective.injOn)).subset ?_
    intro t ht
    simpa using ht
  refine Filter.eventually_cofinite.mpr (hfin.subset fun t ht => ?_)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at ht ⊢
  intro i
  by_contra hti
  have hpos : 0 < t.prod (rh · ^ ·) := polyradius_prod_pow_pos₂ h0 t
  rw [abs_of_pos hpos] at ht
  have := (radPow_le_single h0 h1 t i).trans
    (pow_le_pow_of_le_one (h0 i).le (h1 i) (not_lt.mp hti))
  linarith [hN i]

theorem bounded_mem {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i ∧ rh i < 1)
    {h : MvPowerSeries (Fin g) C'} (hh : ∀ t, ‖coeff t h‖ ≤ 1) :
    h ∈ polyradiusTateAlgebra C' g rh ∧ polyradiusGaussNorm rh h ≤ 1 := by
  have h0 : ∀ i, 0 < rh i := fun i => (hrh i).1
  have h1 : ∀ i, rh i ≤ 1 := fun i => (hrh i).2.le
  have hw : ∀ t, ‖coeff t h‖ * t.prod (rh · ^ ·) ≤ t.prod (rh · ^ ·) := fun t =>
    (mul_le_mul_of_nonneg_right (hh t) (polyradius_prod_pow_pos₂ h0 t).le).trans (one_mul _).le
  refine ⟨?_, polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => (hw t).trans (radPow_le_one h0 h1 t)⟩
  exact squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ h0 t).le) hw
    (radPow_tendsto hrh)

theorem dprime_apply (gc : Fin g → MvPowerSeries (Fin g) C')
    (f : MvPowerSeries (Fin g) C') : vectorFieldDerivation gc f = ∑ i, gc i * powerSeriesPartialDeriv i f := by
  classical
  suffices H : ∀ s : Finset (Fin g),
      (∑ i ∈ s, gc i • powerSeriesPartialDeriv i : Derivation C' (MvPowerSeries (Fin g) C')
        (MvPowerSeries (Fin g) C')) f = ∑ i ∈ s, gc i * powerSeriesPartialDeriv i f from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem tateVectorFieldBound_thm : tateVectorFieldBound C' g := by
  intro gc hgc rh hrh f hf
  have h0 : ∀ i, 0 < rh i := fun i => (hrh i).1
  have hgT : ∀ i, gc i ∈ polyradiusTateAlgebra C' g rh := fun i => (bounded_mem hrh (hgc i)).1
  have hterm : ∀ i, gc i * powerSeriesPartialDeriv i f ∈ polyradiusTateAlgebra C' g rh := fun i =>
    mul_mem (hgT i) (isRestricted_powerSeriesPartialDeriv h0 i hf)
  rw [dprime_apply]
  refine ⟨sum_mem fun i _ => hterm i, fun c hc0 hc => ?_⟩
  have hb : ∀ i, polyradiusGaussNorm rh (gc i * powerSeriesPartialDeriv i f) ≤ c * polyradiusGaussNorm rh f := by
    intro i
    rw [polyradiusGaussNorm_mul h0 (hgT i) (isRestricted_powerSeriesPartialDeriv h0 i hf)]
    have hg1 := (bounded_mem hrh (hgc i)).2
    have hd := polyradiusGaussNorm_powerSeriesPartialDeriv_le h0 i hf
    have hf0 := polyradiusGaussNorm_nonneg rh f
    calc polyradiusGaussNorm rh (gc i) * polyradiusGaussNorm rh (powerSeriesPartialDeriv i f)
        ≤ 1 * (polyradiusGaussNorm rh f / rh i) :=
          mul_le_mul hg1 hd (polyradiusGaussNorm_nonneg _ _) zero_le_one
      _ = 1 / rh i * polyradiusGaussNorm rh f := by ring
      _ ≤ c * polyradiusGaussNorm rh f := mul_le_mul_of_nonneg_right (hc i) hf0
  have hC : 0 ≤ c * polyradiusGaussNorm rh f := mul_nonneg hc0 (polyradiusGaussNorm_nonneg rh f)
  classical
  suffices H : ∀ s : Finset (Fin g), (∑ i ∈ s, gc i * powerSeriesPartialDeriv i f) ∈ polyradiusTateAlgebra C' g rh ∧
      polyradiusGaussNorm rh (∑ i ∈ s, gc i * powerSeriesPartialDeriv i f) ≤ c * polyradiusGaussNorm rh f from (H Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨zero_mem _, ?_⟩
    simpa [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero] using hC
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ⟨add_mem (hterm j) ih.1,
      (polyradiusGaussNorm_add_le_max h0 (hterm j) ih.1).trans (max_le (hb j) ih.2)⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
