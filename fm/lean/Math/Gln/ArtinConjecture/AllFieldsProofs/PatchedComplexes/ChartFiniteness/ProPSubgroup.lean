import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.NormalProPSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.SylowPreimage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem exists_isProP_le_coprime_relIndex {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)}
    (le : T ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) :
    ∃ J' : Subgroup (GA K M), J' ≤ J ∧ IsCompactOpenSubgroupAt T J' ∧ IsProP p J' ∧ Nat.Coprime p (J'.relIndex J) := by
  obtain ⟨J₀, sub, nor, hJ₀, pp⟩ := exists_normal_isProP_le le hJ
  obtain ⟨J', -, le', hJ', pp', cop⟩ := exists_isProP_coprime_relIndex_of_normal hJ hJ₀ sub nor pp
  exact ⟨J', le', hJ', pp', cop⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
