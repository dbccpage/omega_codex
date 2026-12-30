import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.ConstantsEmbeddingExistence

noncomputable section

namespace PadicSections
namespace G

theorem constants_embedding_holds : PadicSections.G.ConstantsEmbeddingExists := by
  intro p l _ _ _ ka K _ _ _ _ _ _ D hR _ _ _ _ _ _ _
  exact exists_constantsEmbedding D (datum_natCast_char_eq_zero (ka := ka) D hR)

end G
end PadicSections

end
