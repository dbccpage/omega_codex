import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.ModuleCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {h R : ℕ} {act : OpenInertiaAction p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]}

theorem sum_senMatrix_mul_groupElement_sub_one_atEveryPrime (hF : Fun_Cut_atEveryPrime p) {N : Matrix (Fin h) (Fin h) ℂ_[p]} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    (hS : SenAtEveryPrime p act N U T) (h1 : SenAtEveryPrime p act N (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) 0)
    (hc : ∀ σ ∈ act.G, ∀ j, ∑ i, U σ i j * (th p (δ i) - 1) = openActionSubst p act σ (th p (δ j) - 1)) (r : Fin R) :
    ∑ l, T l r * zA p (th p (δ l) - 1) = LogarithmicVectorField p N (zA p (th p (δ r) - 1)) := by
  have hid : psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (W71.Ex.identityLatticeMap p h) = id := funext ab_psh_id
  have h2 := (hF h R h 1 act act N N U _ T 0 hS h1 1 (W71.Ex.identityLatticeMap p h)
    (Matrix.of fun _ l => th p (δ l) - 1) act.G act.G_open fun τ hτ => ⟨fun i => ?_, ?_⟩).2
  · have h3 := congrFun (congrFun h2 0) r
    rw [hid, Matrix.zero_mul, add_zero, Matrix.map_id] at h3
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · funext l
    simp [acZ, W71.Ex.identityLatticeMap, Finset.sum_apply, Pi.single_apply]
  · rw [hid, Matrix.map_id, Matrix.one_mul, one_mul, inv_one, mul_one]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← hc τ hτ j, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_comm]

end

end

end AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
