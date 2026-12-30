import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.OnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.LowMoves

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one)
open JetModuleSystems.S (one deg_map mulCoeffMatrix_map quasiIso_for_most_places)
open MumfordTateTateForms.LU MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {e a a₀ q : BoxSides c.b c.V} {v : Win c.F}
theorem _root_.TranscendenceDegreeOne.E.lift_statement_holds : NodeLiftStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ =>
  ⟨fq.mono fun _ F D _ _ _ h => let ⟨_, F⟩ := F D; lift F h, fun _ H h => ⟨lowMoveFamily (c.good _ ((h.and (c.τ_sc 3 (i := 1) (by omega) 1)).mono fun j h i => by
    have := (h.1 (.inl i)).1; have := h.2; simp only at this; omega)) H⟩⟩

end TranscendenceDegreeOne.E.Lf
