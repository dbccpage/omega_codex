import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.TorsionPointFibres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.TorsionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.NonvanishingOnLine.TranslationComposition

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
open AbsoluteGrothendieck.W71.Sn
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
  (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)

def pjR : openDiscConvergentSubring p h →+* PowerSeries CC := (restrictionToSigmaHom io β).comp (openDiscShiftRingHom hζ)
theorem lineRestriction_apply (g : openDiscConvergentSubring p h) : pjR io β hζ g = res p io β ζ g := restrictionToSigmaHom_apply io β _
theorem lineRestriction_convergentLogOneAddVariable (i : Fin h) : pjR io β hζ (convergentLogOneAddVariable i) = PowerSeries.C (β (Pi.single i 1)) * PowerSeries.X := by
  rw [lineRestriction_apply, res, convergentLogOneAddVariable, shift_log hζ, onS_log]
theorem lineRestriction_convergentConstantHom (a : ℂ_[p]) : pjR io β hζ (convergentConstantHom a) = PowerSeries.C (io a) := by
  rw [lineRestriction_apply, res]
  show onS io β (shift p ζ (MvPowerSeries.C a)) = _
  rw [torsionShift_C₃, onS_C]
theorem lineRestriction_iwasawa (g : padicIntMvPowerSeries p h) : pjR io β hζ (pjZ g) = res p io β ζ (iA p g) := by
  rw [lineRestriction_apply, iA_eq_zA]; rfl
theorem lineRestriction_boundaryRowMatrix (δ : Fin R → Fin h → ℤ_[p]) (r : Fin R) : pjR io β hζ (boundaryRowMatrix δ () r) = dL io β ζ δ r := by
  show pjR io β hζ (pjZ _) = _
  rw [map_sub, map_sub, map_one, map_one, lineRestriction_iwasawa, dL]
theorem lineRestriction_cuspVectorMatrix (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) (k : Fin f) (r : Fin R) :
    pjR io β hζ (cuspVectorMatrix ρ r k) = cuspVectorOnLine io β ζ ρ k r := lineRestriction_iwasawa io β hζ _

theorem lineRestriction_eulerOnConvergentSeries {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hβ : IsNonzeroWeightOneForm io N β) (g : openDiscConvergentSubring p h) :
    pjR io β hζ (eulerOnConvergentSeries N g) = PowerSeries.X * PowerSeries.derivative (R := CC) (pjR io β hζ g) := by
  rw [lineRestriction_apply, lineRestriction_apply, res, res, eulerOnConvergentSeries, shift_discEuler_comm N hζ g.2, onS_deriv, LogarithmicVectorField, ← restrictionToSigmaHom_apply, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (PowerSeries.C (R := CC)) (hβ.2.2.2 i)
  simp only [map_sum, map_mul] at e
  simp only [map_mul, map_add, map_one, map_sum]
  simp only [restrictionToSigmaHom_apply, onS_X, onS_C, onS_log, ← mul_assoc, ← Finset.sum_mul, e]
  ring

include hζ in
theorem dL_dotProduct_wL_eq_zero {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}
    (H : IsCuspSplittingData p n act N U T δ ρ lam) (k : Fin f) : dL io β ζ δ ⬝ᵥ cuspVectorOnLine io β ζ ρ k = 0 := by
  have := congrArg (pjR io β hζ) (congrFun (congrFun (boundaryRowMatrix_mul_cuspVectorMatrix H) ()) k)
  simpa only [Matrix.mul_apply, map_sum, map_mul, lineRestriction_boundaryRowMatrix, lineRestriction_cuspVectorMatrix, Matrix.zero_apply, map_zero, dotProduct] using this

theorem exists_preimage_rootOfUnity {x : CC} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) : ∃ z : ℂ_[p], io z = x ∧ z ^ m = 1 := by
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (Polynomial.X ^ m - Polynomial.C (1 : ℂ_[p]))).mem_range_of_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1) (i := io) (x := x) (by simp [hx])
  exact ⟨z, hz, io.injective (by rw [map_pow, hz, hx, map_one])⟩

variable [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : W72.Lin io β)
include hio hL
theorem holomorphic_lineRestriction (g : openDiscConvergentSubring p h) : Hol β (pjR io β hζ g) := by
  rw [lineRestriction_apply]
  exact ((W71.Fn.fn_fun CC io h β hio hL).2.2.2.2.2.2.2.2.2 _ (shift_H hζ g.2)).1
theorem exists_value_lineRestriction_eq_torsionEval {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : Tors β ψ) :
    ∃ (η : Fin h → ℂ_[p]) (hη : IsPrimePowerTorsionPoint p η), ∀ g, L0.val β ψ (pjR io β hζ g) = io (pjE hη g) := by
  obtain ⟨⟨m, hm⟩, -⟩ := id hψ
  choose z hz hz' using fun i => exists_preimage_rootOfUnity io (pow_ne_zero m (Fact.out : p.Prime).ne_zero) (hm (Pi.single i 1))
  refine ⟨z * ζ, torsionPoint_mul ⟨m, hz'⟩ hζ, fun g => ?_⟩
  rw [lineRestriction_apply, res, ((W71.Fn.fn_fun CC io h β hio hL).2.2.2.2.2.2.2.2.2 _ (shift_H hζ g.2)).2 ψ z hψ
    fun i => (hz i).symm, shift_shift_eq_shift_mul ⟨m, hz'⟩ hζ g.2, torsionEval_apply]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
