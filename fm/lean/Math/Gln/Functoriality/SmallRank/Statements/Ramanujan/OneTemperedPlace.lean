import Gln.Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
open NumberField
open NumberField.InfinitePlace.Completion
namespace CyclicBaseChange
open RamanujanSelberg
def OneAny : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, IsHeckeEigenformAlmostEverywhere f.φ → (∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) ∨
  (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∨ (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ) →
  f.Tempered
end CyclicBaseChange
