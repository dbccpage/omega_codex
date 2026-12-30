import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDefs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
namespace ArtinSoluble.C.Deep
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def HasCond (n : ℕ) (c : ℤ_[p]ˣ →* (Qp p)ˣ) : Prop :=
  ∀ u : ℤ_[p]ˣ, (p : ℤ_[p]) ∣ u - 1 → (c u = 1 ↔ (p : ℤ_[p]) ^ n ∣ u - 1)

structure IsCyc (H : Subgroup (Γ p)) (n : ℕ) (θ : Γ p → (Qp p)ˣ) : Prop where
  char : P.IsChar H θ
  finite : ∃ k : ℕ, ∀ g ∈ H, θ g ^ p ^ k = 1
  cyc : ∃ c, HasCond n c ∧ ∀ g ∈ H, Deg g 0 0 → θ g = c (cyclotomicCharacter (Qp p) p g.toRingEquiv)

noncomputable def size (p n : ℕ) (k : ℤ) : ℝ := √p ^ (n * (1 - 2 * k))

end ArtinSoluble.C.Deep
