import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.FoxDerivativeIdentity

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem psh_eq {h h' : ℕ} (M : Fin h → Fin h' → ℤ_[p]) (f : padicIntMvPowerSeries p h) : psh p M f = binomialSubstRingHom M f := by
  rw [binomialSubstRingHom_apply]; rfl

theorem psh_th {h h' : ℕ} (q : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h' → ℤ_[p])) (a : Fin h → ℤ_[p]) :
    psh p (latticeMapMatrix₂ p q) (th p a) = th p (q a) := by
  have ha : a = ∑ j, a j • Pi.single j (1 : ℤ_[p]) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have e : q a = ∑ j, a j • latticeMapMatrix₂ p q j := by
    conv_lhs => rw [ha]
    rw [map_sum]; simp only [map_smul, latticeMapMatrix₂]
  rw [e, binomialMonomial_sum, psh_eq, th, map_prod]
  exact Finset.prod_congr rfl fun j _ => substitution_onePlusXPow_eq_th_smul _ j _

theorem psh_single {h h' R : ℕ} (M : Fin h → Fin h' → ℤ_[p]) (r : Fin R) :
    (fun r' => psh p M ((Pi.single r (1 : padicIntMvPowerSeries p h) : Fin R → padicIntMvPowerSeries p h) r')) = Pi.single r 1 := by
  funext r'
  rcases eq_or_ne r' r with rfl | hr
  · simp [psh_eq]
  · simp [Pi.single_eq_of_ne hr, psh_eq]

theorem transportMatrix_unique {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1)
    (Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h))
    (hΨ : ∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) =
      Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r))
    (hF : ∀ r : Fin M.R, M.D (M.b r : X.F) = Pi.single r 1) : Ψ = Ψ' := by
  refine Matrix.ext fun i r => ?_
  have := congrFun (hΨ _ (M.b r).2) i
  rw [hF r, psh_single, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  exact this

theorem foxDerivation_basis_eq_single₂ {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : Data p M act c up U) (r : Fin M.R) : M.D (M.b r : X.F) = Pi.single r 1 := by
  rw [hD.2.1.2.1 r, fin_castAdd_zero_eq₂]
