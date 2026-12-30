import Mathlib

namespace ResidualImage
open Polynomial

def IsTwistMor {W E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (r : W → Module.End E V) (χ : W → Eˣ) (N f : Module.End E V) : Prop :=
  (∀ w, f * r w = (χ w : E) • (r w * f)) ∧ f * N = N * f

def HomTateTwistVanishing : Prop :=
  ∀ (W E V : Type) [Group W] [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (r : W →* (Module.End E V)ˣ) (χ : W → Eˣ) (deg : W → ℤ)
    (N : Module.End E V) (φ : W) (s u : (Module.End E V)ˣ),
    r φ = s * u → Commute s u → (s : Module.End E V).IsSemisimple →
    IsNilpotent ((u : Module.End E V) - 1) →
    (∀ f, IsTwistMor (fun w => ((r w * u ^ (-deg w) : (Module.End E V)ˣ) : Module.End E V)) χ N f →
      f = 0) →
    ∀ f, IsTwistMor (fun w => (r w : Module.End E V)) χ N f → f = 0

def KisinRingSmoothPointComparison : Prop :=
  ∀ (R₀ R₁ R' E : Type) [CommRing R₀] [IsNoetherianRing R₀] [CommRing R₁] [Algebra R₀ R₁]
    [CommRing R'] [Field E] (ϖ : R₀) [IsLocalization.Away ϖ R₁] (π : R₀ →+* R')
    (𝔪 : Ideal R₁) [𝔪.IsPrime] (𝔮 : Ideal R') (d : ℕ),
    Function.Surjective π → RingHom.ker π ≤ nilradical R₀ →
    𝔮.comap π = 𝔪.comap (algebraMap R₀ R₁) →
    Nonempty (AdicCompletion 𝔪 R₁ ≃+* MvPowerSeries (Fin d) E) →
    (∃! P, P ∈ minimalPrimes R₁ ∧ P ≤ 𝔪) ∧ ∃! P, P ∈ minimalPrimes R' ∧ P ≤ 𝔮

def IsSteinbergPair {E : Type} [Field E] {m : ℕ} (q : ℕ) (Φ T : Matrix (Fin m) (Fin m) E) : Prop :=
  IsUnit Φ ∧ (T - 1) ^ m = 0 ∧ (T - 1) ^ (m - 1) ≠ 0 ∧ Φ * T = T ^ q * Φ

def SteinbergAdjointCohomology : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] (m q : ℕ) (Φ T : Matrix (Fin m) (Fin m) E), 2 ≤ q →
    IsSteinbergPair q Φ T → ∀ f : Matrix (Fin m) (Fin m) E, f * T = T * f →
      (f * Φ = Φ * f → ∃ c : E, f = c • 1) ∧ (f * Φ = (q : E) • (Φ * f) → f = 0)

abbrev FamRing (E : Type) [Field E] (m : ℕ) := MvPowerSeries (Option (Fin m × Fin m)) E

noncomputable def genericMatrixNearOne (E : Type) [Field E] (m : ℕ) : Matrix (Fin m) (Fin m) (FamRing E m) :=
  1 + Matrix.of fun i j => MvPowerSeries.X (some (i, j))

def HasSteinbergSemisimplification {W E : Type} [Group W] [Field E] {m : ℕ} (q : ℕ) (deg : W →* Multiplicative ℤ)
    (ρ : W → Matrix (Fin m) (Fin m) E) : Prop :=
  ∃ a : E, a ≠ 0 ∧ ∀ w, (ρ w).charpoly =
    ∏ i : Fin m, (X - C ((a * ((q : E) ^ (i : ℕ))⁻¹) ^ (deg w).toAdd))

def SteinbergLiftLocus : Prop :=
  ∀ (W E R E' : Type) [Group W] [Field E] [CharZero E] [CommRing R] [IsNoetherianRing R]
    [Algebra E R] [Field E'] [Algebra E E'] (m q : ℕ) (deg : W →* Multiplicative ℤ) (φ τ : W)
    (ρ : W →* Matrix (Fin m) (Fin m) R) (x : R →ₐ[E] E) (ψ : R →ₐ[E] FamRing E m)
    (u : (FamRing E m)ˣ),
    2 ≤ q → (deg φ).toAdd = 1 →
    IsSteinbergPair q ((ρ φ).map x) ((ρ τ).map x) → HasSteinbergSemisimplification q deg (fun w => (ρ w).map x) →
    Nonempty (AdicCompletion (RingHom.ker x) R ≃ₐ[E] MvPowerSeries (Fin (m ^ 2)) E) →
    (u : FamRing E m) = 1 + MvPowerSeries.X none →
    (∀ a, MvPowerSeries.constantCoeff (ψ a) = x a) →
    (∀ w, (ρ w).map ψ * genericMatrixNearOne E m = ((u ^ (deg w).toAdd : (FamRing E m)ˣ) : FamRing E m) •
      (genericMatrixNearOne E m * ((ρ w).map x).map MvPowerSeries.C)) →
    ∀ P ∈ minimalPrimes R, P ≤ RingHom.ker x → ∀ x' : R →ₐ[E] E', P ≤ RingHom.ker x' →
      HasSteinbergSemisimplification q deg (fun w => (ρ w).map x')

noncomputable def wtSpace {V : Type} [AddCommGroup V] [Module ℂ V] (q : ℕ) (Φ : Module.End ℂ V)
    (j : ℝ) : Submodule ℂ V :=
  ⨆ (μ : ℂ) (_ : ‖μ‖ ^ 2 = (q : ℝ) ^ j), Φ.maxGenEigenspace μ

def IsPure {V : Type} [AddCommGroup V] [Module ℂ V] (q : ℕ) (Φ N : Module.End ℂ V) (w : ℝ) : Prop :=
  (∀ μ, Φ.HasEigenvalue μ → ∃ i : ℤ, ‖μ‖ ^ 2 = (q : ℝ) ^ (w + i)) ∧
    ∀ i : ℕ, Set.BijOn (N ^ i) (wtSpace q Φ (w + i)) (wtSpace q Φ (w - i))

def PureWeilDeligneRegularMonodromy : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (m q : ℕ)
    (Φ N : Module.End ℂ V) (w : ℝ) (ξ : ℂ), 2 ≤ q → 1 ≤ m → ξ ≠ 0 →
    Φ.charpoly = ∏ i : Fin m, (X - C (ξ * (q : ℂ) ^ (i : ℕ))) →
    N * Φ = (q : ℂ) • (Φ * N) → IsPure q Φ N w →
    N ^ (m - 1) ≠ 0 ∧ ∃ b : Module.Basis (Fin m) ℂ V,
      (∀ i, Φ (b i) = (ξ * (q : ℂ) ^ (i : ℕ)) • b i) ∧
      (∀ i j : Fin m, (j : ℕ) = i + 1 → N (b j) = b i) ∧ ∀ i : Fin m, (i : ℕ) = 0 → N (b i) = 0

def SteinbergInertiaUnipotent : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] (m n : ℕ) (g v : Matrix (Fin m) (Fin m) E), 0 < n →
    g ^ n = 1 → Commute g v → IsNilpotent (v - 1) → (g * v).charpoly = (X - 1) ^ m → g = 1

def SteinbergRestrictionIrreducible : Prop :=
  ∀ (G E V : Type) [Group G] [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (r : G →* Module.End E V) (σ : G) (c : E) (T : Module.End E V)
    (H : Subgroup G), H.index ≠ 0 →
    (∀ p : Submodule E V, (∀ g, p.map (r g) ≤ p) →
      ∃ p' : Submodule E V, (∀ g, p'.map (r g) ≤ p') ∧ IsCompl p p') →
    r σ = c • T → IsNilpotent (T - 1) → (T - 1) ^ (Module.finrank E V - 1) ≠ 0 →
    ∀ p : Submodule E V, (∀ g ∈ H, p.map (r g) ≤ p) → p = ⊥ ∨ p = ⊤

def regularNilpotent (E : Type) [Field E] (m : ℕ) : Matrix (Fin m) (Fin m) E :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0

def SteinbergLiftOfTrivial : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (l m : ℕ) [Fact l.Prime] (ε : G →* ℚ_[l])
    (κ : G → ℚ_[l]), Continuous ε → Continuous κ → (∀ g, ‖ε g - 1‖ < 1) → (∀ g, ‖κ g‖ ≤ 1) →
    (∀ g h, κ (g * h) = κ g + ε g * κ h) →
    ∃ (a : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℚ_[l]), Continuous ρ ∧
      (∀ g i j, ‖(ρ g - 1) i j‖ < 1) ∧ (∀ g i j, j < i → ρ g i j = 0) ∧
      (∀ g i, ρ g i i = (ε g ^ (i : ℕ))⁻¹) ∧
      (∀ σ, ε σ = 1 → ρ σ = IsNilpotent.exp (κ σ • (l : ℚ_[l]) ^ a • regularNilpotent ℚ_[l] m)) ∧
      (1 ≤ m → ((l : ℚ_[l]) ^ a • regularNilpotent ℚ_[l] m) ^ (m - 1) ≠ 0) ∧ regularNilpotent ℚ_[l] m ^ m = 0

end ResidualImage
