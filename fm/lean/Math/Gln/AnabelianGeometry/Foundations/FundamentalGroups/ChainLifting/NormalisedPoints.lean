import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.FrobeniusData

namespace PadicSections
namespace G

open MoebiusChainField SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

def TowerLeChainFieldNormalised : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → p.Prime →
    CharP k p → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) → l.Prime → p ≠ l → 3 ≤ n →
    PtNorm a → ((MarkedLineTower l a : IntermediateField _ _) ≤ chF l a)

theorem reducedTowerLeResidueRange_ofN (hA : TowerLeChainFieldNormalised) (hC : ClosureResidueFieldIsAlgClosed) (hS : RatFuncMemResidueRange) (hL : ReducedChainMemResidueRange) :
    ReducedTowerLeResidueRange := by
  intro K _ p l n a u hl hn ha hu P y
  have hpn := GenusZeroFrobeniusInstance.ptNorm_abar_of_good ha hu
  obtain ⟨hu0, hp, hpl, hch, hfin, hinj⟩ := hu
  have hAI := hA (ClosureResidueField u) p l n (abar u a) (hC K u) hp hch hfin hl hpl hn hpn
  have hle : chF l (abar u a) ≤ MoebiusChainField.rj P (hS K l n a u P) := by
    unfold chF
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨S, hz⟩
    obtain ⟨m, hm⟩ := hL K p l n a u hl hn ha ⟨hu0, hp, hpl, hch, hfin, hinj⟩ P z S hz
    exact ⟨m, hm⟩
  have hy := hle (hAI y.2)
  obtain ⟨m, hm⟩ := hy
  exact ⟨m, hm⟩

end G
end PadicSections
