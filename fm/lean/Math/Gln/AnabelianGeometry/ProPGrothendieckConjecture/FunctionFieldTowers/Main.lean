import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.CliffordLinearSystemDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisStableSubfieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulSurfaceGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Ramification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FullTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.SubfieldDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerAscent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.SemilinearTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.LinearCombinations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Stabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part03

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem gn_holds₂ : GenusBasicProperties k := genusBasicProperties_holds k
theorem ga_holds₂ : TowerGaloisCorrespondence k Q := towerGaloisCorrespondence_holds k Q
theorem tf_holds₂ : SurfaceGroupTorsionFree₂ p Q a b := surface_group_torsion_free p Q a b
theorem clf_holds₂ : CliffordBound k := cliffordBound_holds k
theorem gal_holds : GaloisSubtowerOfLevelFamily p k Q a b := gal_of p k Q a b (gn_holds₂ k) (ga_holds₂ k Q) (tf_holds₂ p Q a b)
theorem functionFieldTower_RK : SurfaceTowerKummerProperty p k Q a b := rk_of p k Q a b (ga_holds₂ k Q)
theorem ram_holds : LowGenusTowerIsFull p k Q a b := ram_of p k Q a b (gn_holds₂ k) (ga_holds₂ k Q) (tf_holds₂ p Q a b) (functionFieldTower_RK p k Q a b)
theorem ful_holds : FullTowerSolutionEqTop k Q := fullTowerSolutionEqTop_of_genus_galois k Q (gn_holds₂ k) (ga_holds₂ k Q)
theorem dsc_holds₂ : SubfieldGaloisDescent := subfieldGaloisDescent_holds
theorem kex_holds : TowerExtensionIsConstantExtension k k' Q := constantExtension_tower_of_finite_orbits k k' Q (finiteOrbitsTranscendenceOne_holds k Q) (finiteOrbitsTranscendenceOne_holds k' Q)
theorem constantExtensionFixedField_holds : ConstantExtensionFixedField k k' Q := constantExtension_fixedField_of_finite_orbits k k' Q (finiteOrbitsTranscendenceOne_holds k Q) (finiteOrbitsTranscendenceOne_holds k' Q)
theorem bcx_holds : TowerConstantExtensionExists k k' Q := tower_constant_extension_of k k' Q (exists_constant_field_extension k k') (constantExtension_map k k') (constantExtensionFixedField_holds k k' Q) (constantExtension_subfield k k') (constantExtension_genus k k')
  (finiteOrbitsTranscendenceOne_holds k Q) (finiteOrbitsTranscendenceOne_holds k' Q) (rational_residue_of_isAlgebraic k) (rational_residue_of_isAlgebraic k') (constantExtension_existsUnique_place k k') (constantExtension_ramification k k' Q)
theorem glu_holds₂ : LinearDisjointnessGluing k k' Q := linearDisjointnessGluing_of_constantExtension k k' Q (gn_holds₂ k) (gn_holds₂ k') (kex_holds k k' Q) (constantExtension_map k k') (constantExtension_fixed_elements k k') (constantExtension_subfield k k')
  (constantExtensionFixedField_holds k k' Q) (constantExtension_genus k k') (rational_residue_of_isAlgebraic k) (rational_residue_of_isAlgebraic k') (constantExtension_existsUnique_place k k') (constantExtension_ramification k k' Q)
theorem twi_holds : SolutionsMoveAlongTwist k Q := solutionsMoveAlongTwist_of_genusBasicProperties k Q (gn_holds₂ k) (ga_holds₂ k Q)
theorem solutionAscendsConstantExtension_holds : SolutionAscendsConstantExtension k k' Q := up_of k k' Q (bcx_holds k k' Q) (glu_holds₂ k k' Q)
theorem solutionDescendsConstantExtension_holds : SolutionDescendsConstantExtension k k' Q := dn_of k k' Q (gn_holds₂ k) (gn_holds₂ k') (ga_holds₂ k Q) (ga_holds₂ k' Q) dsc_holds₂ (twi_holds k' Q) (glu_holds₂ k k' Q)
  (kex_holds k k' Q) (finiteOrbitsTranscendenceOne_holds k Q) (rational_residue_of_isAlgebraic k) (constantExtension_existsUnique_place k k')
theorem function_field_tower_statements_hold : GenusBasicProperties k ∧ TowerGaloisCorrespondence k Q ∧ SurfaceGroupTorsionFree₂ p Q a b ∧ CliffordBound k ∧ GaloisSubtowerOfLevelFamily p k Q a b ∧ SurfaceTowerKummerProperty p k Q a b ∧ LowGenusTowerIsFull p k Q a b ∧ FullTowerSolutionEqTop k Q ∧ SubfieldGaloisDescent ∧
    TowerConstantExtensionExists k k' Q ∧ LinearDisjointnessGluing k k' Q ∧ SolutionAscendsConstantExtension k k' Q ∧ SolutionDescendsConstantExtension k k' Q ∧ SolutionsMoveAlongTwist k Q :=
  ⟨gn_holds₂ k, ga_holds₂ k Q, tf_holds₂ p Q a b, clf_holds₂ k, gal_holds p k Q a b, functionFieldTower_RK p k Q a b, ram_holds p k Q a b, ful_holds k Q, dsc_holds₂,
    bcx_holds k k' Q, glu_holds₂ k k' Q, solutionAscendsConstantExtension_holds k k' Q, solutionDescendsConstantExtension_holds k k' Q, twi_holds k Q⟩
end ProPGrothendieck
