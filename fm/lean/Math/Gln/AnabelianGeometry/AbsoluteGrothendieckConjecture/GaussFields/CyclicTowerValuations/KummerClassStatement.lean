import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

def isStableGaussField {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) : Prop :=
  ∀ (E E' : Subfield CC) (T : Finset CC), S.FF ≤ E → E ≤ E' → finsetAlgebraicOver S.FF T →
    (E' : Set CC) ⊆ closure (Subfield.closure ((S.FF : Set CC) ∪ (T : Set CC)) : Set CC) →
    ∃ (m : ℕ) (b : Fin m → CC), (∀ i, b i ∈ E' ∧ ‖b i‖ = 1) ∧
      ∀ x ∈ E', ∃ a : Fin m → CC, (∀ i, a i ∈ E ∧ ‖a i‖ ≤ ‖x‖) ∧ x = ∑ i, a i * b i

def kummerClassLemmaOfStable.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    isStableGaussField S →
    ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
      (D : Fin S.g → CC → CC) (P : isometricAutFixing S.FF → ℤ_[p])
      (f : ℕ → CC) (rf : ℕ → ℕ → CC) (κf : ℕ → isometricAutFixing S.FF → ℤ_[p]),
      isKummerData S ε r κ → isLogDerivations S D →
      (∀ k, f k ∈ S.FF ∧ f k ≠ 0 ∧ isCompatiblePowRoots p (f k) (rf k) ∧
        isKummerMap S.FF ε (rf k) (κf k)) →
      (∀ k σ, PadicInt.toZModPow k (P σ) = PadicInt.toZModPow k (κf k σ)) →
      (∀ j, Filter.Tendsto (fun k => D j (f k) / f k) Filter.atTop (nhds 0)) →
      ∀ γ : isometricAutFixing S.FF, (∀ w : CC, ‖w‖ ≤ 1 → ‖γ.1 w - w‖ < 1) → P γ = 0

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

end
