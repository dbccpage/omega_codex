import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def rootTwistingAutExistsAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC), isCompatibleRootsOfUnity p ε → isGaussVariableRootSystem S r →
    ∀ a : Fin S.g → ℤ_[p], ∃ K : Subfield CC, IsClosed (K : Set CC) ∧ S.FF0 ≤ K ∧
      (∀ i n, r i n ∈ K) ∧ ∃ τ : K ≃+* K,
        (∀ b : K, ‖((τ b : K) : CC)‖ = ‖(b : CC)‖) ∧
        (∀ b : K, (b : CC) ∈ S.FF0 → ((τ b : K) : CC) = b) ∧
        ∀ i n (h : r i n ∈ K),
          ((τ ⟨r i n, h⟩ : K) : CC) = ε n ^ (PadicInt.toZModPow n (a i)).val * r i n

def rootTwistingAutExists.{u} : Prop := forAllGaussFieldSettings.{u} rootTwistingAutExistsAt

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
