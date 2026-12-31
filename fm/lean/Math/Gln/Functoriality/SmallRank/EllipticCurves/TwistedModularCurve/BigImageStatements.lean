import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
noncomputable section
namespace MoretBaillyTheory.T
def BigImageUniform : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), TR k → IsEllipticCurveOver k W → ¬ IsDihedralCurve k W → ∃ B : Finset ℕ, ∀ c : ℕ,
  ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → SplC l (tf k W 5) → (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a) ∧
    ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → Full k ρ
def BigImageChebotarev : Prop := ∀ (k N N' : Fld) (W : WeierstrassCurve Qb) (b : ℕ) (σ : G), TR k → IsEllipticCurveOver k W → ¬ IsDihedralCurve k W →
  tf k W 5 ≤ N → GalOver ⊥ N → N ≤ N' → GalOver ⊥ N' → FiniteDimensional ℚ N' → σ ∈ Gal N →
  ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l N ∧ UnramIn l N' ∧
    (∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsFrob ⊥ P φ ∧ σ⁻¹ * φ ∈ Gal N') ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a) ∧
    ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → Full k ρ
end MoretBaillyTheory.T
