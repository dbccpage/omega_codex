import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.IterateGrowthBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.EquivalenceClassSums

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι]
  {r μ δ : ℝ} {l0 l1 : ι → CC} {G E : Matrix ι ι (PowerSeries CC)}

def nearColumnsPart (l1 : ι → CC) (μ : ℝ) (w : ι → PowerSeries CC) (j1 : ι) : ι → PowerSeries CC := fun j =>
  if ‖l1 j - l1 j1‖ ≤ μ then w j else 0

theorem mulVec_nearColumnsPart_apply (w : ι → PowerSeries CC) (j1 i : ι) :
    (G *ᵥ nearColumnsPart l1 μ w j1) i = ∑ j ∈ Finset.univ.filter (fun j => ‖l1 j - l1 j1‖ ≤ μ), G i j * w j := by
  simp only [Matrix.mulVec, dotProduct, nearColumnsPart, mul_ite, mul_zero]
  rw [Finset.sum_filter]

theorem isBoundedOnClosedDisc_nearColumnsPart (w : ι → PowerSeries CC) (hw : ∀ j, isBoundedOnClosedDisc r (w j)) (j1 j : ι) :
    isBoundedOnClosedDisc r (nearColumnsPart l1 μ w j1 j) := by
  simp only [nearColumnsPart]; split_ifs
  · exact hw j
  · exact isBoundedOnClosedDisc_zero

theorem isBoundedOnClosedDisc_farRowsPart {v : ι → PowerSeries CC} (hv : ∀ i, isBoundedOnClosedDisc r (v i)) (y : CC) (i : ι) :
    isBoundedOnClosedDisc r (farRowsPart l0 μ y v i) := by
  simp only [farRowsPart]; split_ifs
  · exact isBoundedOnClosedDisc_zero
  · exact hv i

theorem eigenvalueComponents_bound (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ) (hE : ∀ i j, Bd r δ (E i j))
    (hG : ∀ i j, Conv r (G i j))
    (hO : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) {w : ι → PowerSeries CC} (hw : ∀ j, isBoundedOnClosedDisc r (w j)) (j1 : ι) :
    vecGaussNorm r (farRowsPart l0 μ (l1 j1) (G *ᵥ nearColumnsPart l1 μ w j1)) ≤ δ / μ * vecGaussNorm r (G *ᵥ nearColumnsPart l1 μ w j1) := by
  obtain ⟨aG, haG, hGa⟩ := cop_unif hr.le (fun i j => isBoundedOnClosedDisc_conv (hG i j))
  have hw0 : 0 ≤ vecGaussNorm r w := vecGaussNorm_nonneg hr.le
  have hwb := vecGaussNorm_bd hw
  refine gaussNorm_farRows_le_of_iterate_bound hr hrμ hδ hδμ hE (K := aG * vecGaussNorm r w) fun m i => ?_
  rw [cop_iter hO]
  have hs : ∀ j, ¬ ‖l1 j - l1 j1‖ ≤ μ → nearColumnsPart l1 μ w j1 j = 0 := fun j hj => by simp [nearColumnsPart, hj]
  have hfb : ∀ j, Bd r (vecGaussNorm r w) (nearColumnsPart l1 μ w j1 j) := fun j => by
    simp only [nearColumnsPart]; split_ifs
    · exact hwb j
    · exact bd_zero hw0
  obtain ⟨-, hb⟩ := cop_N_iter (y := l1 j1) hr hrμ hw0 hs hfb m
  have hμ : 0 ≤ μ := (inv_pos.mpr hr).le.trans hrμ
  exact bd_mono (cop_mulVec_bd hr.le haG (by positivity) hGa hb i) (le_of_eq (by ring))

theorem farRow_nearColumnsPart_bound (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ) (hE : ∀ i j, Bd r δ (E i j))
    (hG : ∀ i j, Conv r (G i j))
    (hO : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) {w : ι → PowerSeries CC} (hw : ∀ j, isBoundedOnClosedDisc r (w j)) (j1 i : ι)
    (hi : ¬ ‖l0 i - l1 j1‖ ≤ μ) :
    Bd r (δ / μ * vecGaussNorm r (G *ᵥ nearColumnsPart l1 μ w j1))
      (∑ j ∈ Finset.univ.filter (fun j => ‖l1 j - l1 j1‖ ≤ μ), G i j * w j) := by
  have hB : ∀ i, isBoundedOnClosedDisc r ((G *ᵥ nearColumnsPart l1 μ w j1) i) :=
    cop_mulVec_B hr.le (fun i j => isBoundedOnClosedDisc_conv (hG i j)) (isBoundedOnClosedDisc_nearColumnsPart w hw j1)
  have h1 := vecGaussNorm_bd (isBoundedOnClosedDisc_farRowsPart (l0 := l0) (μ := μ) hB (l1 j1)) i
  simp only [farRowsPart, if_neg hi] at h1
  rw [← mulVec_nearColumnsPart_apply]
  exact bd_mono h1 (eigenvalueComponents_bound hr hrμ hδ hδμ hE hG hO hw j1)

end
end AbsoluteGrothendieck.W72.Core
