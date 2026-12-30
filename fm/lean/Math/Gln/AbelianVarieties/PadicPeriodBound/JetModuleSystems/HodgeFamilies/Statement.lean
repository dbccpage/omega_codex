import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.LatticeFamilies

open Matrix Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)

def All (p : ∀ {m n k l : ℕ} {Δ : Fam m n k}, Δ.Tower l → Prop) : Prop :=
  ∀ (m n k l : ℕ) (Δ : Fam m n k) (T : Δ.Tower l), 0 < k → l.Prime → Δ.Crys → T.Wit → p T
def Spread : Prop := All fun {_ _ _ _ Δ} _ => ∀ d t (P : Δ.Pol d t) (y : UniversalCover₂ P.V.x) (a : Fin t → ℤ), AlgebraicIndependent ℚ y.1.1 →
  P.V.Hdg y (a ·) → ∀ᶠ y' in 𝓝 y, P.V.Hdg y' (a ·)
def Tate : Prop := All fun {_ n k l Δ} T => ∀ (y : UniversalCover₂ Δ.x) (u : Fin n → ℤ), (∀ i, ∃ r : ℚ, y.1.1 i = r) → Δ.Hdg (u ·) y →
  ∃ (S : Finset (Fin n → ℤ)) (e : ℤ), e ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, σ I = I → ∃ u' ∈ S, ∀ a,
    e • (fun i => (u i : ZMod (l ^ a))) ᵥ* (T.γ a σ y y).1.1 = T.χ a σ ^ k • fun i => (u' i : ZMod (l ^ a))
def Abs : Prop := All fun {_ n _ _ Δ} _ => ∀ d t (P : Δ.Pol d t) (y : UniversalCover₂ P.V.x) (a : Fin t → ℤ), AlgebraicIndependent ℚ y.1.1 →
  P.V.Hdg y (a ·) → ∀ (σ : ℂ ≃+* ℂ) (y' : UniversalCover₂ Δ.x), y'.1.1 = σ ∘ (P.η y).1.1 →
    ∃ u' : Fin n → ℚ, Δ.Hdg (u' ·) y' ∧ σ ∘ Δ.deRhamCoordinates₃ (fun i => (a ᵥ* P.ι) i) (P.η y) = Δ.deRhamCoordinates₃ (u' ·) y'

def Line : Prop := All fun {m n _ _ Δ} _ => m = 0 → Submodule.span ℚ (Set.range fun g => (Δ.ρ g).1.map (Int.cast : ℤ → ℚ)) = ⊤ →
  (∃ g, (Δ.ρ g).1 ≠ 1 ∧ IsNilpotent ((Δ.ρ g).1 - 1)) → ∀ (y : UniversalCover₂ Δ.x) (u : Fin n → ℤ), Transcendental ℚ (universalCoverComplexValue y) → Δ.Hdg (u ·) y → u = 0

def hyp (x ε : ℂ) : ℂ := ∑' j : ℕ, (Gamma (j + ε + 1 / 2) / (Gamma (1 / 2) * Gamma (j + ε + 1))) ^ 5 * x ^ (j + ε)
def comb (c : Fin 5 → ℤ) (x : ℂ) : ℂ := ∑ j, c j * (2 * Real.pi * I)⁻¹ ^ (j : ℕ) * iteratedDeriv j (hyp x) 0
def Five : Prop := ∀ (c : Fin 5 → ℤ) (x : ℂ), c ≠ 0 → ‖x‖ < 1 → x ∈ slitPlane → comb c x = 0 → deriv (comb c) x = 0 → IsAlgebraic ℚ x

end MumfordTateTateForms.AH
