import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TateModuleExistenceStatement

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def DivisibleGroupPrimaryTorsionStructure : Prop :=
  ∀ (G : Type) [AddCommGroup G] (l : ℕ) [Fact l.Prime] (d : ℕ), (∀ x : G, ∃ y, l • y = x) →
    (∀ j : ℕ, Nat.card {x : G // l ^ j • x = 0} = l ^ (d * j)) →
    ∃ ι : (Fin d → ℚ_[l]) →+ G, (∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) ∧
      ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0

def TorsionCardEq : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (m : ℕ),
    Nat.card (T.TorsionQuotient m) = Nat.card {x : ThetaQuotientGroup T // m • x = 0}

def PairingHasIntegralMatrix : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ →
    ∀ (n : Type) [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T), (∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) →
      (∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0) → ∃ Ψ : Matrix n n ℤ_[l], IsTorsionBasisWithWeilPairing l T ζ ι Ψ

def PairingOnProducts : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (T T' : ThetaVarietyData K Ω) (l : ℕ) [Fact l.Prime]
    (ζ : ℕ → Ω), IsCompatibleRootsOfUnity₄ l ζ → ∀ (n n' : Type) [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]),
    IsTorsionBasisWithWeilPairing l T ζ ι Ψ → IsTorsionBasisWithWeilPairing l T' ζ ι' Ψ' → IsTorsionBasisWithWeilPairing l (T.prod T') ζ (tlP ι ι') (Matrix.fromBlocks Ψ 0 0 Ψ')

theorem not_dvd_pow {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) (j : ℕ) : ¬ p ∣ l ^ j := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)
  exact hne this.symm

theorem existsTorsionBasisWithWeilPairing_of_parts (hA : DivisibleGroupPrimaryTorsionStructure) (hJ : TorsionCardEq) (hB : S2 → PairingHasIntegralMatrix) (hC : PairingOnProducts) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) (hS2 : S2) :
    ExistsTorsionBasisWithWeilPairing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' l _ ζ hne hζ
  refine ⟨?_, fun n n' _ _ ι ι' Ψ Ψ' h1 h2 => hC K Ω T T' l ζ hζ n n' ι ι' Ψ Ψ' h1 h2⟩
  have hl : l.Prime := Fact.out
  have hdiv : ∀ x : ThetaQuotientGroup T, ∃ y, l • y = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H X =>
      obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT l (by simpa using not_dvd_pow hp hl hne 1)).1 X
      refine ⟨cl T Y, ?_⟩
      show ((l • Y : T.M) : ThetaQuotientGroup T) = _
      exact (QuotientAddGroup.eq_iff_sub_mem).2 hY
  have hcnt : ∀ j : ℕ, Nat.card {x : ThetaQuotientGroup T // l ^ j • x = 0} = l ^ (2 * h * j) := by
    intro j
    rw [← hJ K Ω T (l ^ j), hCn p K k Ω hp hU h T hT (l ^ j) (not_dvd_pow hp hl hne j), ← pow_mul,
      mul_comm j]
  obtain ⟨ι, h1, h2⟩ := hA (ThetaQuotientGroup T) l (2 * h) hdiv hcnt
  obtain ⟨Ψ, hΨ⟩ := hB hS2 p K k Ω hp hU h T hT l ζ hne hζ (Fin (2 * h)) ι h1 h2
  exact ⟨ι, Ψ, hΨ⟩

end TateModuleExistenceStatement
end G
end PadicSections
