import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.NormalProPSubgroup.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem exists_normal_isProP_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)}
    (le : T ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) :
    ∃ J₀ : Subgroup (GA K M), J₀ ≤ J ∧ (∀ g ∈ J, ∀ h ∈ J₀, g * h * g⁻¹ ∈ J₀) ∧ IsCompactOpenSubgroupAt T J₀ ∧ IsProP p J₀ :=
  ArtinAllFieldsProofs.NormalProPSubgroup.exists_normal_compactOpen_isProP le hJ

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
