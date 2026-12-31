import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_eq_zero_of_weight_ne_one_atEveryPrime (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) {Y : Type} (a : padicInertiaSubgroup p → Y → Y)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {m : ℕ} (x : Fin m → Y → ℂ_[p])
    (k : Fin m → ℤ) (hx : ∀ i, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H (k i) (x i))
    (hli : LinearIndependent ℂ_[p] x) (c : Fin m → ℂ_[p])
    (hφ : AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p a H 1 (∑ i, c i • x i)) (i : Fin m) (hi : k i ≠ 1) : c i = 0 := by
  refine hT hp H (1 - k i) (c i) hH (sub_ne_zero.2 (Ne.symm hi)) fun σ hσ => ?_
  have h := CleanQuotientHodgeTate.cl_wt_key p a x k hx hli c hφ σ hσ i
  have h2 : σ • ((σ⁻¹ • c i) * cyclotomicCharPow p σ (k i)) = σ • (cyclotomicCharPow p σ 1 * c i) := by rw [h]
  rw [CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_fix_chi, CleanQuotientHodgeTate.cl_fix_chi,
    CleanQuotientHodgeTate.cl_smul_inv_smul] at h2
  simp only [cyclotomicCharPow_eq_chi_zpow, zpow_one] at h2 ⊢
  have hx0 := chi_galois_ne_zero p (σ : padicAbsGaloisGroup p)
  rw [zpow_sub₀ hx0, zpow_one, div_mul_eq_mul_div, div_eq_iff (zpow_ne_zero _ hx0)]
  exact h2.symm

end

end AbsoluteGrothendieck.W71.Ex
