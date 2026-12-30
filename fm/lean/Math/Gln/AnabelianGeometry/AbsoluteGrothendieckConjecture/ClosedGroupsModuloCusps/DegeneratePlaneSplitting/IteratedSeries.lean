import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.GaussNormWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.NormTransport

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.ConstantClassPlane hiding ex
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  {h : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → K} {r : Fin 2 → ℝ} {a b : ℝ}

theorem iteratedSeries_exp (y : Fin 2 → K) : twoVariableSeriesEquivPlane (T0.ex (m := 1) y) = ConstantClassPlane.ex (y 0) (y 1) := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_twoVariableSeriesEquivPlane, co_ex]
  show T0.ex (m := 1) y _ = _
  simp [T0.ex, Fin.prod_univ_two, div_mul_div_comm]

theorem iteratedSeries_Eu (f : PS 1 K) : twoVariableSeriesEquivPlane (WeightedEulerOperator ![1, 0] f) = PlaneEulerOperator (twoVariableSeriesEquivPlane f) := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_twoVariableSeriesEquivPlane, planeCoeff_planeEulerOperator, planeCoeff_twoVariableSeriesEquivPlane]
  show WeightedEulerOperator ![1, 0] f _ = _
  simp [WeightedEulerOperator, Fin.sum_univ_two]

theorem iteratedSeries_convergent_and_gaussNorm_le (ha : 0 < a) (hb : 0 < b) (h0 : a ≤ r 0) (h1 : b ≤ r 1) {g : PS 1 K} {C : ℝ} (hg : HasGaussNormLe r g C) :
    T2 a b (twoVariableSeriesEquivPlane g) ∧ g2 a b (twoVariableSeriesEquivPlane g) ≤ C := by
  have hr : ∀ i, 0 ≤ (![a, b] : Fin 2 → ℝ) i := fun i => (radii_fin_two_pos ha hb i).le
  have h2 : HasGaussNormLe ![a, b] g C := Le_mono_r hr (Fin.forall_fin_two.2 ⟨h0, h1⟩) hg
  rw [twoVariableSeriesEquivPlane_spec.1]
  exact ⟨(T2_iff ha hb g).1.2 h2.1, (T2_iff ha hb g).2 ▸ nu_gauss_le hr h2⟩

theorem exists_Rp_iteratedSeries_of_DLe (ha : 0 < a) (hb : 0 < b) (h0 : a ≤ r 0) (h1 : b ≤ r 1) {f : PS 1 K} {C : ℝ}
    (hf : DLe β Set.univ r f C) : ∃ T g, IsConvergentDecomposition (β 0) (β 1) a b ⊤ (twoVariableSeriesEquivPlane f) T g ∧ ∀ x ∈ T, g2 a b (g x) ≤ C := by
  obtain ⟨T, g, -, rfl, hg⟩ := hf
  refine ⟨T, fun x => twoVariableSeriesEquivPlane (g x), ⟨?_, fun x hx => ⟨(iteratedSeries_convergent_and_gaussNorm_le ha hb h0 h1 (hg x hx)).1, fun _ _ => Subfield.mem_top _⟩⟩,
    fun x hx => (iteratedSeries_convergent_and_gaussNorm_le ha hb h0 h1 (hg x hx)).2⟩
  simp only [map_sum, map_mul, br, iteratedSeries_exp]

theorem AA_iteratedSeries_of_mem_HD (ha : 0 < a) (hb : 0 < b) (h0 : a ≤ r 0) (h1 : b ≤ r 1) {f : PS 1 K} (hf : f ∈ CharacterSumFunctions β Set.univ r) :
    AA (β 0) (β 1) a b ⊤ (twoVariableSeriesEquivPlane f) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨T, g, h2, -⟩ := exists_Rp_iteratedSeries_of_DLe ha hb h0 h1 hC
  exact ⟨T, g, h2⟩

theorem sp_iteratedSeries_le (ha : 0 < a) (hb : 0 < b) (h0 : a ≤ r 0) (h1 : b ≤ r 1) (hβ : ∀ i x y, β i (x + y) = β i x + β i y)
    {ν : PS 1 K → ℝ} (hν : IsMultiplicativeSpectralNorm β r ν) {f : PS 1 K} (hf : f ∈ CharacterSumFunctions β Set.univ r) :
    ConstantClassPlane.sp (β 0) (β 1) a b (twoVariableSeriesEquivPlane f) ≤ ν f := by
  have hr : ∀ i, 0 ≤ r i := Fin.forall_fin_two.2 ⟨ha.le.trans h0, hb.le.trans h1⟩
  obtain ⟨C, hC⟩ := nu_bound hν
  have hm : ∀ n, f ^ n ∈ CharacterSumFunctions β Set.univ r := fun n => (characterSumSubring₂ hr hβ ⊤).pow_mem hf n
  have hp : ∀ n, ν (f ^ (n + 1)) = ν f ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ((hν.1 _ (hm _)).2 f hf).1, ih, ← pow_succ]
  have g0 : ∀ u : IteratedPowerSeries K, 0 ≤ gn (β 0) (β 1) a b u := fun u => Real.sInf_nonneg fun _ hx => hx.1
  refine nu_le_of_pow (C := C) (hν.1 f hf).1 fun n => ?_
  have h2 : gn (β 0) (β 1) a b (twoVariableSeriesEquivPlane f ^ (n + 1)) ≤ C * ν f ^ (n + 1) := by
    rw [← map_pow, ← hp]
    exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨(hC _ (hm _)).1, exists_Rp_iteratedSeries_of_DLe ha hb h0 h1 (hC _ (hm _)).2⟩
  have h3 : ConstantClassPlane.sp (β 0) (β 1) a b (twoVariableSeriesEquivPlane f) ≤ gn (β 0) (β 1) a b (twoVariableSeriesEquivPlane f ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) :=
    ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (g0 _) _⟩ n
  have h4 : 0 ≤ ConstantClassPlane.sp (β 0) (β 1) a b (twoVariableSeriesEquivPlane f) := Real.iInf_nonneg fun k => Real.rpow_nonneg (g0 _) _
  refine (pow_le_pow_left₀ h4 h3 _).trans (le_trans (le_of_eq ?_) h2)
  rw [one_div, ← Nat.cast_succ, Real.rpow_inv_natCast_pow (g0 _) (Nat.succ_ne_zero n)]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
