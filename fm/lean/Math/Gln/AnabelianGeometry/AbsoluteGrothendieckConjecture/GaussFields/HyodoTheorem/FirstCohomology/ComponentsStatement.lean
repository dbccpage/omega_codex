import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FiniteLevelStatement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def characterComponentsExistAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → ∀ (m0 : ℕ) (s : Fin S.g → isometricAutFixing S.FF), isKummerDualGenerators S κ m0 s → ∀ k : ℕ,
    ∃ comp : (Fin S.g → Fin (p ^ k)) → CC → CC,
      (∀ b, ∀ a ∈ rootTowerLevel S r (m0 + k),
        comp b a ∈ rootTowerLevel S r (m0 + k) ∧ ‖comp b a‖ ≤ ‖S.de‖⁻¹ * ‖a‖) ∧
      (∀ b, ∀ a ∈ rootTowerLevel S r (m0 + k), ∀ a' ∈ rootTowerLevel S r (m0 + k),
        comp b (a - a') = comp b a - comp b a') ∧
      (∀ a ∈ rootTowerLevel S r (m0 + k), ∑ b, comp b a = a) ∧
      (∀ b j, ∀ a ∈ rootTowerLevel S r (m0 + k), (s j).1 (comp b a) = ε k ^ (b j : ℕ) * comp b a) ∧
      (∀ b j, ∀ a ∈ rootTowerLevel S r (m0 + k), comp b ((s j).1 a) = ε k ^ (b j : ℕ) * comp b a) ∧
      (∀ a ∈ rootTowerLevel S r (m0 + k), comp 0 a ∈ rootTowerLevel S r m0)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
