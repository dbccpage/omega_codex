import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.TestVector

namespace ArtinSoluble.P

open PadicHodge Filter in
def PadicPeriodTheoremForCharacter (p : ℕ) [Fact p.Prime] : Prop :=
  7 ≤ p → ∀ f, 0 < f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C)
    (H : Subgroup (Γ p)) (σ : Type) [Fintype σ] (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p]) (μ : Γ p → (Qp p)ˣ)
    (r : ℕ), IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsChar H μ → f * r = H.index →
    ∃ h : (Chars p σ → Γ p → Qp p) → ZMod f → Fin r → MvPowerSeries σ B.F, (∀ c ν i, Bdd (h c ν i)) ∧
      ∀ χ, ∃ (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ p → Qp p) →ₗ[Qp p] ZMod f → Fin r → Qp p),
        (∀ᶠ n in atTop, IsGraded H (twist (ofChar μ) (along π (B.θ ℓ n * χ))) n (κ n)) ∧
        ∀ c, IsFamily H π (ofChar μ) c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
          algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

structure Statement (p : ℕ) [Fact p.Prime] : Prop where
  P2_3 : P2_3 p
  P8_2 : P8_2 p
  P8_3 : P8_3 p
  P9_2 : P9_2 p
  P10_1c : PadicPeriodTheoremForCharacter p

end ArtinSoluble.P
