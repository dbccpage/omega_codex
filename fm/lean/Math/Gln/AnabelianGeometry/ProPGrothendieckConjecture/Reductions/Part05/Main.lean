import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.IntegerRingEmbeddings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.RingHomExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Lemmas.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part02.Part02

namespace ProPGrothendieck.GrothendieckReductions.S
theorem tr_holds₂ : TR := tr_of auxiliaryReduction_holds₂
theorem pa_holds₂ : PA := seventhReduction_of_hypotheses ringHomExtension_holds le_holds (lm_of ringHomExtension_holds)
theorem pe_holds₂ : PE := eighthReduction_of_hypotheses sh_holds (fifthReduction_of_hypothesis sh_holds) pa_holds₂ (ps_of le_holds (fifthReduction_of_hypothesis sh_holds) (lm_of ringHomExtension_holds) pa_holds₂)
theorem pk_holds₂ : PK := ninthReduction_of_hypothesis sh_holds
theorem sy0_of_sy1 (h : SY1) : SY0 := h thirdReduction_holds cyclic_auxiliary_statement_holds auxiliaryReduction_holds₂ tr_holds₂ (rw_of xa_holds) is_holds
theorem ma0_of_sy1_parallelWeightTwo (sy : SY1) (va : HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree) : VarietyOfPlaneOverNumberField :=
  varietyOfPlaneOverNumberField_of (sy0_of_sy1 sy) (metabelianQuotients_of₃ va (ProPGrothendieck.GrothendieckReductions.auxiliary_claim_of_inputs ProPGrothendieck.GrothendieckReductions.torusEmbeddingLifting_holds ProPGrothendieck.GrothendieckReductions.additiveDifferentiableLiftLinear_holds) tr_holds₂ (fourthReduction_of_hypothesis ringHomExtension_holds) xa_holds pe_holds₂ pk_holds₂ (pl_of secondReduction_holds (firstReduction_of_hypothesis auxiliaryReduction_holds₂) tr_holds₂ layerAuxStatement_holds pk_holds₂)) (tenthReduction_of_hypothesis pe_holds₂) kf_holds xa_holds is_holds
theorem lc_of_tl (tl : HilbertEigenformVarieties.PlaneDeterminedByOnePlace) : LC := lc_of tl pk_holds₂ kf_holds xa_holds is_holds
theorem lg0_of_sy1_parallelWeightTwo_tl (sy : SY1) (va : HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree) (tl : HilbertEigenformVarieties.PlaneDeterminedByOnePlace) : LG0 := sixthReduction_of_hypotheses (lc_of_tl tl) (ma0_of_sy1_parallelWeightTwo sy va) tr_holds₂
end ProPGrothendieck.GrothendieckReductions.S
