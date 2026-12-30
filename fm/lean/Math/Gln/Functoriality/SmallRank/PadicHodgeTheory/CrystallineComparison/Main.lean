import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Main

namespace PerfectRingCohomology
theorem cris : T.Cris := Z.cris_of_pc3 fun p _ => pc3 p (almostFiniteness_holds p)
theorem cris' (l : ℕ) [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (h : UnitarySimilitudeShimura.WeilCoh W) (h' : EtIn W) : W.Cris :=
  cris l W h h'
theorem dimAll : T.DimTan ∧ T.DimTanGe ∧ T.DimLe ∧ T.DimEq ∧ T.BoxCrystallineQuotientExists ∧ T.Disj ∧ T.BoxEta :=
  ⟨dimTan, dimTanGe, dimLe, dimEq, boxCrystallineQuotientExists_holds, disj, boxEta⟩
end PerfectRingCohomology
