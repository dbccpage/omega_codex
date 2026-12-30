import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
namespace EtaleCohomologyTheory
theorem main_weilCoh (l : ℕ) [Fact l.Prime] : UnitarySimilitudeShimura.WeilCoh (W l) := weilCoh l
theorem main_etIn (l : ℕ) [Fact l.Prime] : PerfectRingCohomology.EtIn (W l) := etIn l
theorem main_etCoh : ∀ (l : ℕ) [Fact l.Prime], ∃ W : UnitarySimilitudeShimura.Coh l, UnitarySimilitudeShimura.WeilCoh W ∧ PerfectRingCohomology.EtIn W := etCoh
end EtaleCohomologyTheory
