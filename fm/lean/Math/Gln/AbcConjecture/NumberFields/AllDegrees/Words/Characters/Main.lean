import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.ArtinHasseFactor
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.IntegerPoint
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.ConstantCoefficient
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.GeneratorCharacter
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.TruncatedDistributions
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.Distributions
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.BlockGenerators
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.CorrectionWeight
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.CorrectionProduct
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.BlockCharacter
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.TowerGenerators
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.DistributionLift
import Gln.AbcConjecture.NumberFields.AllDegrees.Words.Characters.Assembly

namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcNumberFields.DegreeFree

theorem charactersExist : CharactersExist :=
  charactersExist_of (fatAtPoints (levelAtPoints (genCharacter evFac)) characterAtInt characterConst)
    (liftAtPoints (valAtBlocks evFac) corrAtMem prodMulCorrAt (evChrAt evFac) (pointAt evFac))

end AbcNumberFields.DegreeFree.Words.Chars
