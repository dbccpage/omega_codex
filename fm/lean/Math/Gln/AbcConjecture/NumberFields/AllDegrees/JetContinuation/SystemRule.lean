import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.HyperplaneModule
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusLevelRenaming
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.DataExists
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.UniformVariables
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TwoRenamings
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.PullbackIndices
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.CombShear
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.UnitRows
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.CongruentRows
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Equivariance
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.IntegerChangeOfVariables
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusInvariance
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusScaling
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.CommonTorusLevels
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.ShearedLetterLevel

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree

theorem systemRuleOf : SystemRuleOf :=
  systemRuleOf_of ruleDataExists carrierSpec ruleMoveOf ruleBase ruleCongr ruleEqui nameMapExtends_holds rulePull torusKeeps
    torusMove ruleFresh combShear ruleSecond hypZeta torusLevelMove

end AbcNumberFields.DegreeFree.Continued
