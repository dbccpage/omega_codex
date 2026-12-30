import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.EigenvalueComponents

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι]
  {r μ δ : ℝ} {l0 l1 : ι → CC} {G E : Matrix ι ι (PowerSeries CC)}

theorem norm_sub_le_refl_symm_trans (l1 : ι → CC) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ j, ‖l1 j - l1 j‖ ≤ μ) ∧ (∀ j j', ‖l1 j' - l1 j‖ ≤ μ → ‖l1 j - l1 j'‖ ≤ μ) ∧
      ∀ a b d, ‖l1 b - l1 a‖ ≤ μ → ‖l1 d - l1 b‖ ≤ μ → ‖l1 d - l1 a‖ ≤ μ :=
  ⟨fun j => by simpa using hμ, fun j j' h => by rwa [norm_sub_rev], fun a b d h1 h2 => norm_sub_le_trans_ultrametric _ _ _ μ h2 h1⟩

theorem comparisonMatrix_components_le (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ) (hE : ∀ i j, Bd r δ (E i j))
    (hG : ∀ i j, Conv r (G i j))
    (hO : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) {w : ι → PowerSeries CC} (hw : ∀ j, isBoundedOnClosedDisc r (w j)) (j1 : ι) :
    vecGaussNorm r (G *ᵥ nearColumnsPart l1 μ w j1) ≤ vecGaussNorm r (G *ᵥ w) := by
  have hμ : 0 < μ := (inv_pos.mpr hr).trans_le hrμ
  have hk : δ / μ < 1 := (div_lt_one hμ).mpr hδμ
  have hk0 : 0 ≤ δ / μ := by positivity
  obtain ⟨hR1, hR2, hR3⟩ := norm_sub_le_refl_symm_trans l1 hμ.le
  set u := fun j => G *ᵥ nearColumnsPart l1 μ w j with hu
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => vecGaussNorm r (u j)) ⟨j1, Finset.mem_univ _⟩
  refine (hj0 j1 (Finset.mem_univ _)).trans ?_
  set m := vecGaussNorm r (u j0)
  by_cases hm : m ≤ 0
  · exact hm.trans (vecGaussNorm_nonneg hr.le)
  push_neg at hm
  have hGB : ∀ i j, isBoundedOnClosedDisc r (G i j) := fun i j => isBoundedOnClosedDisc_conv (hG i j)
  obtain ⟨i, hi⟩ := exists_closedDiscGaussNorm_eq_vecGaussNorm hm
  have hD : ‖l0 i - l1 j0‖ ≤ μ := by
    by_contra hD
    have h1 := vecGaussNorm_ge (r := r) (v := farRowsPart l0 μ (l1 j0) (u j0)) i
    simp only [farRowsPart, if_neg hD] at h1
    rw [hi] at h1
    have h2 := eigenvalueComponents_bound hr hrμ hδ hδμ hE hG hO hw j0
    nlinarith
  have hsplit : (G *ᵥ w) i = u j0 i +
      ∑ j ∈ Finset.univ.filter (fun j => ¬ ‖l1 j - l1 j0‖ ≤ μ), G i j * w j := by
    show (G *ᵥ w) i = (G *ᵥ nearColumnsPart l1 μ w j0) i + _
    rw [mulVec_nearColumnsPart_apply, Finset.sum_filter_add_sum_filter_not]
    rfl
  have hrest : Bd r (δ / μ * m) (∑ j ∈ Finset.univ.filter (fun j => ¬ ‖l1 j - l1 j0‖ ≤ μ), G i j * w j) := by
    refine bound_sum_filter_of_bound_classes (fun a b => ‖l1 b - l1 a‖ ≤ μ) hR1 hR2 hR3 _ ?_ _ hr.le (by positivity) fun j1 hj1 => ?_
    · intro j j' hjj' hj h'
      exact hj (hR3 j0 j' j h' (hR2 j j' hjj'))
    · have hi1 : ¬ ‖l0 i - l1 j1‖ ≤ μ := fun h' => hj1 (by
        have := norm_sub_le_trans_ultrametric (l1 j1) (l0 i) (l1 j0) μ (by rwa [norm_sub_rev]) hD
        exact this)
      exact bd_mono (farRow_nearColumnsPart_bound hr hrμ hδ hδμ hE hG hO hw j1 i hi1)
        (mul_le_mul_of_nonneg_left (hj0 j1 (Finset.mem_univ _)) hk0)
  have hBu : isBoundedOnClosedDisc r (u j0 i) := cop_mulVec_B hr.le hGB (isBoundedOnClosedDisc_nearColumnsPart w hw j0) i
  have hBr : isBoundedOnClosedDisc r (∑ j ∈ Finset.univ.filter (fun j => ¬ ‖l1 j - l1 j0‖ ≤ μ), G i j * w j) :=
    isBoundedOnClosedDisc_of_bd hrest
  have := closedDiscGaussNorm_le_add_of_lt hr.le hBu hBr (by
    refine (closedDiscGaussNorm_le_of_bound hrest).trans_lt ?_
    rw [hi]; nlinarith)
  rw [← hsplit, hi] at this
  exact this.trans (vecGaussNorm_ge i)

end
end AbsoluteGrothendieck.W72.Core
