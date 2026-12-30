import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.SUnitLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.HeckeCharacterArchimedeanExponent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul ord_open)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (D pinf_D_eq_one cp_D_eq_one_of_ne ord_D ord_eq_zero_of_component_eq_one ord_one ord_inv ord_zpow cp_mul_zpow_inv_eq_one pinf_mul_zpow_inv_eq_one pinf_algebraMap_eq_mixedEmbedding ord_alg toC
  placeCoord_mul placeCoord_one placeCoord_unit_ne_zero continuous_placeCoord archCharacter_mul archCharacter_one norm_archCharacter_unit continuous_archCharacter_comp ui val_ui_eq_pinf)

variable {k : Type} [Field k] [NumberField k]

def r (t : InfinitePlace k → ℝ) (x : EE k) : ℝ := ∑ w, t w * w.mult * Real.log ‖cz w x‖

theorem r_mul (t : InfinitePlace k → ℝ) (x y : (EE k)ˣ) : r t ((x : EE k) * y) = r t x + r t y := by
  unfold r
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [placeCoord_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (placeCoord_unit_ne_zero w x)) (norm_ne_zero_iff.2 (placeCoord_unit_ne_zero w y)), mul_add]

theorem r_one (t : InfinitePlace k → ℝ) : r t (1 : EE k) = 0 := by
  unfold r
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [placeCoord_one]
  simp

end GeneralLinearForms.GodementJacquet.HeckeCharacterArchimedeanExponent
