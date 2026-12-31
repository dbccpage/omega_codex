import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.WeightRules
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Uniqueness

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senWeight_rules_holds_atEveryPrime : SenWeightRulesAtEveryPrime p := by
  intro hp
  exact ⟨fun f γ γ' h1 h2 => hasSenWeight_unique_atEveryPrime hp f γ γ' h1 h2, hasSenWeight_zero,
    fun f g γ H hH hfg hf => hasSenWeight_congr_of_eqOn_open f g γ H hH hfg hf,
    fun f g γ δ hf hg => ⟨hasSenWeight_add hf hg, hasSenWeight_sub hf hg⟩,
    fun ι s f γ hs => hasSenWeight_sum s f γ hs,
    fun f γ r H hH hr hf => hasSenWeight_const_mul f γ r H hH hr hf, exists_open_fixing_rootsOfUnity,
    fun c k l H hH hl hc => hasSenWeight_padicLogSeries c k l H hH hl hc⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
