import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.MainEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ValuesOnBranchesEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff constantCoeff)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
open Cx.Pt.Loc
theorem localValues_image_condition (π : c.Pt p) (e : BoxSides c.b c.V) (R : Le' (c := c) 4 1 (π.r ·)) : WholeJetLaws π e where
  loc := exists_whole_change_order
  cen := wholeJets_change_centre
  ex _ := ⟨SidesAgreeExceptOrderOne.localData_fits_of_exact, fun _ _ => exists_value_of_wholeJets R⟩
  val _ _ _ _ _ _ := whole_and_eq_bar_of_value R
  fam := family_copy_and_op
  mul _ _ _ _ _ _ W f := v_mul R (bar_V R W f) W f
  chg := localValues_under_change R
  brn _ _ i x x' X := values_on_branches R (fun _ => bar_V R (SidesAgreeExceptOrderOne.localData_fits_of_exact X)) i x x' X
theorem whole_jets_laws : BranchesFirstProperty := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => localValues_image_condition
theorem whole_jets_are_images : WholeJetsAreImages := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ X l d _ f =>
  v_img R (bar_V R (SidesAgreeExceptOrderOne.localData_fits_of_exact X) f) X f l d

end TranscendenceDegreeOne.E
