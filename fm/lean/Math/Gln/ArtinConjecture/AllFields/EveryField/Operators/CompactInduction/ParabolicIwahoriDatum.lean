import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.IwahoriDatum.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Th
open _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Sh Topology
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem exists_iwahoriDatum (X : Side p K) {B : Blk N M K} (le : B.V ⊆ wild p K) {J : Subgroup (GA K M)} (co : IsCompactOpenSubgroupAt B.V J) (int : J ≤ cong 1 K M)
    {Q : Subgroup (GA K N)} (hQ : ∀ b, b ∈ Q ↔ ∃ g ∈ J, ∃ t, B.IsTri X (part (wild p K) b) g t) {V} (hV : V ∈ 𝓝 (1 : GA K N)) :
    ∃ I C L τ, IwahoriDatum (wild p K) Q I C L τ ∧ ∀ k ∈ C, part (wild p K) k ∈ V := BlockIwahoriDecomposition.main X (finite_wild p K) le co int hQ hV

end ArtinAllFields.EF.Op.Th
