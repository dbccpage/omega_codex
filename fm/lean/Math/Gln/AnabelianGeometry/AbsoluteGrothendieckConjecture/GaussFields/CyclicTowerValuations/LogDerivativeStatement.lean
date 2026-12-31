import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.KummerClassStatement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

def isKummerClassDlogZero {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) (ε : ℕ → CC) (D : Fin S.g → CC → CC)
    (Q : isometricAutFixing S.FF → ℤ_[p]) : Prop :=
  ∃ (f : ℕ → CC) (rf : ℕ → ℕ → CC) (κf : ℕ → isometricAutFixing S.FF → ℤ_[p]),
    (∀ k, f k ∈ S.FF ∧ f k ≠ 0 ∧ isCompatiblePowRoots p (f k) (rf k) ∧
      isKummerMap S.FF ε (rf k) (κf k)) ∧
    (∀ k σ, PadicInt.toZModPow k (Q σ) = PadicInt.toZModPow k (κf k σ)) ∧
    (∀ j, Filter.Tendsto (fun k => D j (f k) / f k) Filter.atTop (nhds 0))

def kummerClassDlogZeroOfStable.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    isStableGaussField S →
    ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
      (D : Fin S.g → CC → CC), isKummerData S ε r κ → isLogDerivations S D →
    ∀ (h : ℕ) (P : isometricAutFixing S.FF → Fin h → ℤ_[p]),
      (∀ i, isKummerClassDlogZero S ε D (fun τ => P τ i)) →
    ∀ (Γ : Set (RingAut CC)) (ρ : RingAut CC → (Fin h → ℤ_[p]) → (Fin h → ℤ_[p])),
      (∀ σ ∈ Γ, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ a ∈ S.FF, σ a ∈ S.FF ∧ σ.symm a ∈ S.FF) ∧
        ∀ w : CC, ‖w‖ ≤ 1 → ‖σ w - w‖ < 1) →
      (∀ σ ∈ Γ, ∀ τ τ' : isometricAutFixing S.FF, τ'.1 = σ * τ.1 * σ⁻¹ → P τ' = ρ σ (P τ)) →
      (∀ v : Fin h → ℤ_[p], (∀ σ ∈ Γ, ρ σ v = v) → v = 0) →
      ∀ τ : isometricAutFixing S.FF, P τ = 0

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

end
