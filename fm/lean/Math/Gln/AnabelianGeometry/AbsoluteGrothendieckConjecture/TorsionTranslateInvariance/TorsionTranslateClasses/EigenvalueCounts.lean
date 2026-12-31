import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.EigenvalueCountComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.ScaledFormsApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.SenOperatorScaling

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e R : ℕ}

theorem inertia_smul_rangeScalingFactor (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ) (σ : padicInertiaSubgroup p) (l : Fin (d + 1)) :
    σ • rangeScalingFactor (p := p) ι N l = rangeScalingFactor (p := p) ι N l := by
  unfold rangeScalingFactor
  split_ifs
  · exact smul_one σ
  · show (σ : padicAbsGaloisGroup p) • ((p : ℂ_[p]) ^ N) = (p : ℂ_[p]) ^ N
    have := map_pow (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) (p : ℂ_[p]) N
    rw [map_natCast] at this
    exact this

open Classical in
theorem eigenvalue_count_torsionTranslate (hp : 3 ≤ p) (hF : FunAuxiliaryStatement p) (hTau : Tau_Cut p) (hO : RestrictionToSigmaRingHom p) (hBC : BaseChangeStatement p)
    (hCmp : Cmp_Cut p) (hCL0 : FreeModuleSplittingOnSigma p) {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hB : Bare p d e R act c up U T) (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (ζ ζ' : Fin (d + 1 + e) → ℂ_[p]) (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) (hζ' : ∃ n : ℕ, ∀ i, ζ' i ^ p ^ n = 1)
    {x x' : Fin R → G.CC} {w w' : Fin R → Fin R → PowerSeries G.CC}
    (hE : EigBasis p (beta p G.io G.θ fun j => c (ι j))
      (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)) x w)
    (hE' : EigBasis p (beta p G.io G.θ fun j => c (ι j))
      (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ' f)) x' w')
    (μ : ℝ) (hμ : 0 < μ) (y : G'.CC) :
    (Finset.univ.filter fun i => IsNearModLattice (fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)) μ y (φ (x i))).card =
      (Finset.univ.filter fun i => IsNearModLattice (fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)) μ y (φ (x' i))).card := by
  have hcc : ∀ j, Continuous (c j) := hB.1.2.2.1
  have hci : ∀ v, (∀ j, c j v = 0) → v = 0 := hB.1.2.2.2.2.1
  have hT : ∀ i j, Tate (T i j) := tate_operator_entry hB
  obtain ⟨η1, hη1, H1⟩ := eigenvalue_counts_near_eq hF hTau hO hBC hCmp G G' ι φ hφ hio hθ c up hcc hci T hT ζ hζ hE μ hμ
  obtain ⟨η2, hη2, H2⟩ := eigenvalue_counts_near_eq hF hTau hO hBC hCmp G G' ι φ hφ hio hθ c up hcc hci T hT ζ' hζ' hE' μ hμ
  obtain ⟨N, hN⟩ := exists_beta_scaled_close G G' ι φ hio hθ c (min η1 η2) (lt_min hη1 hη2)
  have hBN := AbsoluteGrothendieck.W72.Iso.bare_of_scale_forms p d e R act c up U T (rangeScalingFactor (p := p) ι N) (rangeScalingFactor_ne ι N)
    (inertia_smul_rangeScalingFactor ι N) hB
  obtain ⟨xN, wN, hEN⟩ := hCL0 hp d e R act _ up U T hBN (d + 1) G' (Function.Embedding.refl _)
  exact (H1 N (fun i => (hN i).trans (min_le_left _ _)) xN wN hEN.1 y).symm.trans
    (H2 N (fun i => (hN i).trans (min_le_right _ _)) xN wN hEN.1 y)

end
end AbsoluteGrothendieck.W72.U
