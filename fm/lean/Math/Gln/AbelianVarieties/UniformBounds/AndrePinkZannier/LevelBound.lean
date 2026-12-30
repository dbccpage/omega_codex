import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BaseLevelBound

set_option autoImplicit false

theorem AndrePinkZannierTheory.P.few (key : SiegelEffective.U.KEY) (lv : SiegelEffective.U.LevelChangeOfLocus) (par : SiegelEffective.U.GenericTupleParameters) (down : SiegelEffective.U.FibrePowerRelationDescent) (tre : SiegelEffective.U.ConeIdealTreeStatement)
    (fth : SiegelEffective.U.FrameAndPassageToGroup) : AndrePinkZannierTheory.FewOptimalAtLevel :=
  SiegelEffective.U.Few0.few key lv par down tre fth
