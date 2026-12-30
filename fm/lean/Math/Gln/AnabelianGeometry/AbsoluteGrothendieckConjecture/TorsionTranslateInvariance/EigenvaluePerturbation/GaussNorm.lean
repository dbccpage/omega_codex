import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r c : ℝ} {f g : PowerSeries CC}

def closedDiscGaussNorm (r : ℝ) (g : PowerSeries CC) : ℝ := ⨆ n : ℕ, ‖PowerSeries.coeff n g‖ * r ^ n

def isBoundedOnClosedDisc (r : ℝ) (g : PowerSeries CC) : Prop := ∃ c : ℝ, Bd r c g

theorem closedDiscGaussNorm_nonneg (hr : 0 ≤ r) : 0 ≤ closedDiscGaussNorm r g :=
  Real.iSup_nonneg fun n => by positivity

theorem closedDiscGaussNorm_le_of_bound (h : Bd r c g) : closedDiscGaussNorm r g ≤ c := ciSup_le fun n => h n

theorem bound_closedDiscGaussNorm (h : isBoundedOnClosedDisc r g) : Bd r (closedDiscGaussNorm r g) g := fun n => by
  obtain ⟨c, hc⟩ := h
  exact le_ciSup (f := fun n => ‖PowerSeries.coeff n g‖ * r ^ n) ⟨c, by rintro _ ⟨m, rfl⟩; exact hc m⟩ n

theorem isBoundedOnClosedDisc_of_bd (h : Bd r c g) : isBoundedOnClosedDisc r g := ⟨c, h⟩
theorem isBoundedOnClosedDisc_add (hr : 0 ≤ r) (hf : isBoundedOnClosedDisc r f) (hg : isBoundedOnClosedDisc r g) : isBoundedOnClosedDisc r (f + g) := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨c', hc'⟩ := hg
  exact ⟨max c c', bd_add hr (bd_mono hc (le_max_left _ _)) (bd_mono hc' (le_max_right _ _))⟩
theorem isBoundedOnClosedDisc_neg (hf : isBoundedOnClosedDisc r f) : isBoundedOnClosedDisc r (-f) := by
  obtain ⟨c, hc⟩ := hf; exact ⟨c, bd_neg hc⟩
theorem isBoundedOnClosedDisc_mul (hr : 0 ≤ r) (hf : isBoundedOnClosedDisc r f) (hg : isBoundedOnClosedDisc r g) : isBoundedOnClosedDisc r (f * g) := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨c', hc'⟩ := hg
  exact ⟨c * c', bd_mul hr hc hc'⟩
theorem isBoundedOnClosedDisc_C (a : CC) : isBoundedOnClosedDisc r (PowerSeries.C a) := ⟨_, bd_C a⟩
theorem isBoundedOnClosedDisc_zero : isBoundedOnClosedDisc r (0 : PowerSeries CC) := ⟨0, bd_zero le_rfl⟩
theorem isBoundedOnClosedDisc_deriv (hr : 0 < r) (hf : isBoundedOnClosedDisc r f) : isBoundedOnClosedDisc r (PowerSeries.derivative (R := CC) f) := by
  obtain ⟨c, hc⟩ := hf; exact ⟨_, bd_deriv hr hc⟩
theorem isBoundedOnClosedDisc_sum {κ : Type*} (hr : 0 ≤ r) (s : Finset κ) (u : κ → PowerSeries CC)
    (h : ∀ i ∈ s, isBoundedOnClosedDisc r (u i)) : isBoundedOnClosedDisc r (∑ i ∈ s, u i) :=
  Finset.sum_induction u (isBoundedOnClosedDisc r) (fun _ _ => isBoundedOnClosedDisc_add hr) isBoundedOnClosedDisc_zero h
theorem isBoundedOnClosedDisc_conv (h : Conv r g) : isBoundedOnClosedDisc r g := by
  obtain ⟨c, -, hc⟩ := conv_bd h; exact ⟨c, hc⟩

theorem closedDiscGaussNorm_zero : closedDiscGaussNorm r (0 : PowerSeries CC) = 0 :=
  le_antisymm (closedDiscGaussNorm_le_of_bound (bd_zero le_rfl)) (Real.iSup_nonneg fun n => by simp)

theorem closedDiscGaussNorm_add_le_max (hr : 0 ≤ r) (hf : isBoundedOnClosedDisc r f) (hg : isBoundedOnClosedDisc r g) :
    closedDiscGaussNorm r (f + g) ≤ max (closedDiscGaussNorm r f) (closedDiscGaussNorm r g) :=
  closedDiscGaussNorm_le_of_bound (bd_add hr (bd_mono (bound_closedDiscGaussNorm hf) (le_max_left _ _)) (bd_mono (bound_closedDiscGaussNorm hg) (le_max_right _ _)))

theorem closedDiscGaussNorm_neg_le (hf : isBoundedOnClosedDisc r f) : closedDiscGaussNorm r (-f) ≤ closedDiscGaussNorm r f := closedDiscGaussNorm_le_of_bound (bd_neg (bound_closedDiscGaussNorm hf))

theorem closedDiscGaussNorm_mul_le (hr : 0 ≤ r) (hf : isBoundedOnClosedDisc r f) (hg : isBoundedOnClosedDisc r g) : closedDiscGaussNorm r (f * g) ≤ closedDiscGaussNorm r f * closedDiscGaussNorm r g :=
  closedDiscGaussNorm_le_of_bound (bd_mul hr (bound_closedDiscGaussNorm hf) (bound_closedDiscGaussNorm hg))

theorem closedDiscGaussNorm_derivative (hr : 0 < r) (hf : isBoundedOnClosedDisc r f) : closedDiscGaussNorm r (PowerSeries.derivative (R := CC) f) ≤ closedDiscGaussNorm r f / r :=
  closedDiscGaussNorm_le_of_bound (bd_deriv hr (bound_closedDiscGaussNorm hf))

theorem norm_constantCoeff_le_closedDiscGaussNorm (hf : isBoundedOnClosedDisc r f) : ‖PowerSeries.constantCoeff f‖ ≤ closedDiscGaussNorm r f := bd_const (bound_closedDiscGaussNorm hf)

theorem C_mul_le (hr : 0 ≤ r) (a : CC) (hg : isBoundedOnClosedDisc r g) : closedDiscGaussNorm r (PowerSeries.C a * g) ≤ ‖a‖ * closedDiscGaussNorm r g :=
  closedDiscGaussNorm_le_of_bound (bd_mul hr (bd_C a) (bound_closedDiscGaussNorm hg))

theorem closedDiscGaussNorm_C_mul (hr : 0 ≤ r) (a : CC) (hg : isBoundedOnClosedDisc r g) : closedDiscGaussNorm r (PowerSeries.C a * g) = ‖a‖ * closedDiscGaussNorm r g := by
  refine le_antisymm (C_mul_le hr a hg) ?_
  by_cases ha : a = 0
  · subst ha; simp only [norm_zero, zero_mul]; exact closedDiscGaussNorm_nonneg hr
  have h1 : g = PowerSeries.C a⁻¹ * (PowerSeries.C a * g) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have h2 := C_mul_le hr a⁻¹ (isBoundedOnClosedDisc_mul hr (isBoundedOnClosedDisc_C a) hg)
  rw [← h1, norm_inv] at h2
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  calc ‖a‖ * closedDiscGaussNorm r g ≤ ‖a‖ * (‖a‖⁻¹ * closedDiscGaussNorm r (PowerSeries.C a * g)) :=
        mul_le_mul_of_nonneg_left h2 hpos.le
    _ = closedDiscGaussNorm r (PowerSeries.C a * g) := by field_simp

theorem closedDiscGaussNorm_le_add_of_lt (hr : 0 ≤ r) (hf : isBoundedOnClosedDisc r f) (hg : isBoundedOnClosedDisc r g) (hlt : closedDiscGaussNorm r g < closedDiscGaussNorm r f) :
    closedDiscGaussNorm r f ≤ closedDiscGaussNorm r (f + g) := by
  have h1 : f = (f + g) + -g := by ring
  have h2 := closedDiscGaussNorm_add_le_max hr (isBoundedOnClosedDisc_add hr hf hg) (isBoundedOnClosedDisc_neg hg)
  rw [← h1] at h2
  rcases le_max_iff.mp h2 with h | h
  · exact h
  · exact absurd (h.trans (closedDiscGaussNorm_neg_le hg)) (not_le.mpr hlt)

section
variable {ι : Type*} [Fintype ι] {v : ι → PowerSeries CC}

def vecGaussNorm (r : ℝ) (v : ι → PowerSeries CC) : ℝ := ⨆ i, closedDiscGaussNorm r (v i)

theorem vecGaussNorm_ge (i : ι) : closedDiscGaussNorm r (v i) ≤ vecGaussNorm r v :=
  le_ciSup (f := fun i => closedDiscGaussNorm r (v i)) (Set.finite_range _).bddAbove i

theorem vecGaussNorm_le (h : ∀ i, closedDiscGaussNorm r (v i) ≤ c) (hc : 0 ≤ c) : vecGaussNorm r v ≤ c := Real.iSup_le h hc

theorem vecGaussNorm_nonneg (hr : 0 ≤ r) : 0 ≤ vecGaussNorm r v := Real.iSup_nonneg fun i => closedDiscGaussNorm_nonneg hr

theorem exists_closedDiscGaussNorm_eq_vecGaussNorm (h : 0 < vecGaussNorm r v) : ∃ i, closedDiscGaussNorm r (v i) = vecGaussNorm r v := by
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [vecGaussNorm, Real.iSup_of_isEmpty] at h
  exact exists_eq_ciSup_of_finite (f := fun i => closedDiscGaussNorm r (v i))

theorem vecGaussNorm_bd (h : ∀ i, isBoundedOnClosedDisc r (v i)) (i : ι) : Bd r (vecGaussNorm r v) (v i) :=
  bd_mono (bound_closedDiscGaussNorm (h i)) (vecGaussNorm_ge i)
end

end
end AbsoluteGrothendieck.W72.Core
