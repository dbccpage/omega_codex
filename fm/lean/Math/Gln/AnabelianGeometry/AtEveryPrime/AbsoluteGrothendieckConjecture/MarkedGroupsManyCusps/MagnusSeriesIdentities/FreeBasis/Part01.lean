import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements


namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top

theorem magnusIdentityOne_freeBasis_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : ExistsMagnusSeriesAnyBasisAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ R b hH
  have hb := hH.2.2.2.1
  refine ⟨fun v => magnusCoeffLimit hb ⟨v, Subgroup.mem_top v⟩, fun w => ?_, fun v => magnusCoeffLimit_nil hb _,
    fun u v => magnusCoeffLimit_mul hb ⟨u, Subgroup.mem_top u⟩ ⟨v, Subgroup.mem_top v⟩,
    fun i => magnusCoeffLimit_gen hb i⟩
  exact AbsoluteGrothendieck.FreeProPHodgeTateWeights.cont_of_mod _ fun r =>
    (magnusCoeffLimit_lc hb r w).comp_continuous (continuous_id.subtype_mk fun v => Subgroup.mem_top v)

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
