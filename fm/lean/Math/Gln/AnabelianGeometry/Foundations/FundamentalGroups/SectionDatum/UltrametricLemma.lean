import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.CyclotomicField
noncomputable section
open Classical Finset Filter MvPolynomial
namespace PadicSections.G.CyclotomicNodeFunctions
section B
variable {C : Type} [NormedField C]
abbrev BivariatePolynomial (C : Type) [NormedField C] := MvPolynomial (Fin 2) C
abbrev Fn (C : Type) := (Fin 2 → C) → C
def sh (P : BivariatePolynomial C) : BivariatePolynomial C := bind₁ (fun j => X j + 1) P
def rp (r : Fin 2 → ℝ) (k : Fin 2 →₀ ℕ) : ℝ := r 0 ^ k 0 * r 1 ^ k 1
def gn (r : Fin 2 → ℝ) (P : BivariatePolynomial C) : ℝ := ⨆ k, ‖(sh P).coeff k‖ * rp r k
def Sk (C : Type) [NormedField C] (k : Fin 2 →₀ ℕ) : BivariatePolynomial C := (X 0 - 1) ^ k 0 * (X 1 - 1) ^ k 1
def HasCoeffNormBound₂ (P : BivariatePolynomial C) (A : ℝ) : Prop := ∀ k, ‖P.coeff k‖ ≤ A
def IsInOpenUnitSquare (r : Fin 2 → ℝ) : Prop := ∀ j, 0 < r j ∧ r j < 1
def Ind (C : Type) [NormedField C] (r : Fin 2 → ℝ) : Prop :=
  IsInOpenUnitSquare r ∧ ∀ (k k' : Fin 2 →₀ ℕ) (a a' : C), a ≠ 0 → ‖a‖ * rp r k = ‖a'‖ * rp r k' → k = k'
def HasCountableNormRange (C : Type) [NormedField C] : Prop := (Set.range fun x : C => ‖x‖).Countable
def IsRadiusAtLevel (l μ : ℕ) (ρ : ℝ) : Prop := lp l (pp l μ) ≤ ρ ∧ ρ ≤ lp l (pp l (μ + 1))
def ev (P : BivariatePolynomial C) : Fn C := fun T => eval T P
def NewtonBasisPolynomial (t : ℕ → C) (i : ℕ) (j : Fin 2) : BivariatePolynomial C := ∏ s ∈ range i, (X j - MvPolynomial.C (t s))
def Sub (l : ℕ) (h : ℝ) (f : Fn C) : Prop := 0 ≤ h ∧ ∃ K : ℝ, ∀ M : ℕ, IsBoundedPolynomialOnRoots (l ^ M) f (K * (l : ℝ) ^ (h * M))
def IsAsymptoticGaussNorm (l : ℕ) (r : Fin 2 → ℝ) (f : Fn C) (t : ℝ) : Prop := ∀ (h K : ℝ) (P : ℕ → BivariatePolynomial C), h < 1 →
  (∀ᶠ M : ℕ in atTop, HasCoeffNormBound₂ (P M) (K * (l : ℝ) ^ (h * M)) ∧ ∀ T, (∀ j, T j ^ l ^ M = 1) → f T = ev (P M) T) →
  Tendsto (fun M => gn r (P M)) atTop (nhds t)
def gz (l : ℕ) (r : Fin 2 → ℝ) (f : Fn C) : ℝ := Classical.epsilon (IsAsymptoticGaussNorm l r f)
def IsApproxLogDerivative (r : Fin 2 → ℝ) (j : Fin 2) (ρ : ℝ) (P : BivariatePolynomial C) (x : C) : Prop := ∃ (P' : BivariatePolynomial C) (k : Fin 2 →₀ ℕ),
  gn r (P * P' - Sk C k) ≤ ρ * rp r k ∧ x = (sh (X j * pderiv j P * P')).coeff k
def IsIsotypicUnderTorsion (l n : ℕ) (y : Fin 2 → ℤ) (f : Fn C) : Prop :=
  ∀ T z : Fin 2 → C, IsPrimePowerTorsionFamily l T → (∀ j, z j ^ l ^ n = 1) → f (T * z) = z 0 ^ y 0 * z 1 ^ y 1 * f T
def Iso (σ : C →+* C) : Prop := ∀ x, ‖σ x‖ = ‖x‖
def mo (u : ℤ × ℤ) (T : Fin 2 → C) : Fin 2 → C := ![T 0 ^ u.1, T 0 ^ u.2 * T 1]
end B
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def PadicComplexCountableNormRange : Prop := ∀ (l : ℕ) [Fact l.Prime], HasCountableNormRange ℂ_[l]
def ExistsIndependentRadii (_E : Cy l C) : Prop := HasCountableNormRange C → ∀ a b : Fin 2 → ℝ, (∀ j, 0 < a j ∧ a j < b j ∧ b j < 1) →
  ∃ r, Ind C r ∧ ∀ j, a j < r j ∧ r j < b j
def GaussNormBasicProperties (_E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ P Q : BivariatePolynomial C, (∀ k, ‖(sh P).coeff k‖ * rp r k ≤ gn r P) ∧
  (gn r P = 0 ↔ P = 0) ∧ gn r (P - Q) ≤ max (gn r P) (gn r Q) ∧ gn r (P * Q) ≤ gn r P * gn r Q ∧
  (∀ A, HasCoeffNormBound₂ P A → gn r P ≤ A) ∧ (∀ T : Fin 2 → C, (∀ j, ‖T j - 1‖ ≤ r j) → ‖ev P T‖ ≤ gn r P) ∧
  (∀ j (c : C), gn r (X j - MvPolynomial.C c) = max (r j) ‖c - 1‖) ∧
  (∀ (c : C) k, gn r (MvPolynomial.C c * Sk C k) = ‖c‖ * rp r k) ∧
  (∀ σ : C →+* C, Iso σ → gn r (MvPolynomial.map σ P) = gn r P) ∧ ∀ j, gn r (X j * pderiv j P) ≤ gn r P / r j
def GaussNormMultiplicativity (_E : Cy l C) : Prop := ∀ r, Ind C r → ∀ P Q : BivariatePolynomial C, gn r (P * Q) = gn r P * gn r Q ∧
  (P ≠ 0 → ∃ (c : C) (k : Fin 2 →₀ ℕ), gn r (P - MvPolynomial.C c * Sk C k) < gn r P) ∧ ∀ n, 0 < n → Ind C (r ^ n)
def GaussNormSubstitutionBound (_E : Cy l C) : Prop := ∀ r r', IsInOpenUnitSquare r → IsInOpenUnitSquare r' → ∀ (φ φ' : Fin 2 → BivariatePolynomial C) (P : BivariatePolynomial C), (∀ j, gn r (φ j - 1) ≤ r' j) →
  gn r (bind₁ φ P) ≤ gn r' P ∧
  (∀ ρ, 0 ≤ ρ → ρ ≤ 1 → (∀ j, gn r (φ j - φ' j) ≤ ρ * r' j) → gn r (bind₁ φ P - bind₁ φ' P) ≤ ρ * gn r' P) ∧
  (Ind C r → Ind C r' → (∀ j, gn r (φ j - 1) = r' j) → gn r (bind₁ φ P) = gn r' P)
def NewtonBasisExpansion (_E : Cy l C) : Prop := ∀ (t t' : ℕ → C) (P : BivariatePolynomial C), ∃ h : ℕ × ℕ →₀ C,
  (P = h.sum fun i c => MvPolynomial.C c * NewtonBasisPolynomial t i.1 0 * NewtonBasisPolynomial t' i.2 1) ∧
  (∀ A, (∀ s, ‖t s‖ ≤ 1 ∧ ‖t' s‖ ≤ 1) → HasCoeffNormBound₂ P A → ∀ i, ‖h i‖ ≤ A) ∧
  ∀ r, IsInOpenUnitSquare r → (∀ s, ‖t s - 1‖ ≤ r 0 ∧ ‖t' s - 1‖ ≤ r 1) → ∀ i, ‖h i‖ * r 0 ^ i.1 * r 1 ^ i.2 ≤ gn r P
def GaussNormTorsionPolynomialBound (_E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → (∃ c : ℝ, ∀ (M : ℕ) j, gn r (X j ^ l ^ M - 1 : BivariatePolynomial C) ≤ c / (l : ℝ) ^ M) ∧
  (∀ (N : ℕ) j, gn r (X j ^ l ^ N - 1 - (X j - 1) ^ l ^ N : BivariatePolynomial C) ≤ r j / l) ∧
  (∀ (u : ℕ) j, ¬ l ∣ u → gn r (X j ^ u - 1 : BivariatePolynomial C) = r j) ∧
  ∀ (M : ℕ) (P : BivariatePolynomial C) (A : ℝ), HasCoeffNormBound₂ P A → (∀ T, (∀ j, T j ^ l ^ M = 1) → ev P T = 0) →
    gn r P ≤ A * max (gn r (X 0 ^ l ^ M - 1 : BivariatePolynomial C)) (gn r (X 1 ^ l ^ M - 1 : BivariatePolynomial C))
def AsymptoticGaussNormSpec (_E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ (h : ℝ) (f : Fn C), h < 1 → Sub l h f → IsAsymptoticGaussNorm l r f (gz l r f)
def GzR (_E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ (h h' : ℝ) (f g : Fn C), h + h' < 1 → Sub l h f → Sub l h' g →
  0 ≤ gz l r f ∧ gz l r (f - g) ≤ max (gz l r f) (gz l r g) ∧ (Ind C r → gz l r (f * g) = gz l r f * gz l r g) ∧
  (∀ P : BivariatePolynomial C, gz l r (ev P) = gn r P) ∧ (∀ f', (∀ T, IsPrimePowerTorsionFamily l T → f T = f' T) → gz l r f = gz l r f') ∧
  (∀ T, IsPrimePowerTorsionFamily l T → (∀ j, ‖T j - 1‖ ≤ r j) → ‖f T‖ ≤ gz l r f) ∧ (∀ η > 0, ∃ P : BivariatePolynomial C, gz l r (f - ev P) ≤ η) ∧
  ∀ A, (∀ m, IsBoundedPolynomialOnRoots (l ^ m) f A) → gz l r f ≤ A
def GzI (_E : Cy l C) : Prop := ∀ r, Ind C r → ∀ (h : ℝ) (f : Fn C), h < 1 → Sub l h f →
  (∀ σ : C →+* C, Iso σ → gz l r (fun T => σ (f T)) = gz l r f) ∧
  (∀ u : ℤ × ℤ, ¬ (l : ℤ) ∣ u.1 → r 0 ≤ r 1 → Sub l h (f ∘ mo u) ∧ gz l r (f ∘ mo u) = gz l r f) ∧
  (∀ z, IsPrimePowerTorsionFamily l z → (∀ j, ‖z j - 1‖ ≤ r j) → gz l r (fun T => f (T * z)) = gz l r f) ∧
  ∀ n : ℕ, (∀ j, r j / l < r j ^ l ^ n) → gz l r (fun T => f (T ^ l ^ n)) = gz l (r ^ l ^ n) f
def zp (z : C) (c : ℤ_[l]) : C := if h : ∃ M, z ^ l ^ M = 1 then z ^ c.appr (Nat.find h) else 1
def PadicMonomialFunction (κ : Fin 2 → ℤ_[l]) : Fn C := fun T => zp (T 0) (κ 0) * zp (T 1) (κ 1)
def PadicPowerOfRootOfUnity (_E : Cy l C) : Prop := (∀ (M : ℕ) (z : C) (c : ℤ_[l]) (u : ℤ), z ^ l ^ M = 1 →
    (l : ℤ_[l]) ^ M ∣ c - u → zp z c = z ^ u) ∧
  (∀ (κ : Fin 2 → ℤ_[l]) (m : ℕ), IsBoundedPolynomialOnRoots (l ^ m) (PadicMonomialFunction κ : Fn C) 1) ∧ ∀ u : ℤ, ¬ (l : ℤ) ∣ u → ‖(u : C)‖ = 1
def pj (E : Cy l C) (n : ℕ) (y : Fin 2 → ℤ) (f : Fn C) : Fn C := fun T => ((l : C) ^ (2 * n))⁻¹ *
  ∑ u ∈ range (l ^ n), ∑ u' ∈ range (l ^ n), E.ε n ^ (-(u * y 0 + u' * y 1)) * f (T * E.nd n u u')
def IsotypicProjectionProperties (E : Cy l C) : Prop := ∀ (n : ℕ) (y y' : Fin 2 → ℤ) (f g : Fn C), IsIsotypicUnderTorsion l n y (pj E n y f) ∧
  (Sub l 0 f → Sub l 0 (pj E n y f)) ∧
  (∀ T, f T = ∑ a ∈ range (l ^ n), ∑ b ∈ range (l ^ n), pj E n ![(a : ℤ), (b : ℤ)] f T) ∧
  (IsIsotypicUnderTorsion l n y' g → ∀ T, IsPrimePowerTorsionFamily l T → pj E n (y + y') (f * g) T = pj E n y f T * g T ∧
    pj E n y g T = if ∀ j, (l : ℤ) ^ n ∣ y j - y' j then g T else 0) ∧
  (∀ n' ≤ n, IsIsotypicUnderTorsion l n' y' f → ¬ (∀ j, (l : ℤ) ^ n' ∣ y j - y' j) → ∀ T, IsPrimePowerTorsionFamily l T → pj E n y f T = 0) ∧
  (Sub l 0 f → IsIsotypicUnderTorsion l n y f → ∃ U, Sub l 0 U ∧ ∀ T, IsPrimePowerTorsionFamily l T → f T = T 0 ^ y 0 * T 1 ^ y 1 * U (T ^ l ^ n))
def IsotypicProjectionNormBound (E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ (n : ℕ) (y : Fin 2 → ℤ) (f : Fn C), Sub l 0 f →
  (∀ j, lp l (pp l n) ≤ r j) → gz l r (pj E n y f) * (r 0 * r 1) ^ l ^ n ≤ gz l r f
def ApproxLogDerivativeProperties (_E : Cy l C) : Prop := ∀ r, Ind C r → ∀ (j : Fin 2) (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (P Q : BivariatePolynomial C) (x y : C),
  (P ≠ 0 → ∃ x, IsApproxLogDerivative r j ρ P x) ∧ (IsApproxLogDerivative r j ρ P x → IsApproxLogDerivative r j ρ Q y →
    (∀ ρ', ρ ≤ ρ' → gn r (P - Q) ≤ ρ' * gn r P → ρ' < 1 → ‖x - y‖ ≤ ρ' / r j) ∧
    (∀ z, IsApproxLogDerivative r j ρ (P * Q) z → ‖z - x - y‖ ≤ ρ / r j) ∧
    (∀ σ : C →+* C, Iso σ → IsApproxLogDerivative r j ρ (MvPolynomial.map σ P) (σ x)) ∧
    ∀ k : Fin 2 →₀ ℕ, P = monomial k 1 → ‖x - k j‖ ≤ ρ / r j)
def IsNearlyFixedQuotient (r : Fin 2 → ℝ) (σ : C →+* C) (κ : Fin 2 → ℤ_[l]) (ρ : ℝ) (A B : Fn C) : Prop :=
  gz l r (fun T => PadicMonomialFunction κ T * σ (A T) * B T - A T * σ (B T)) ≤ ρ * gz l r A * gz l r B
def HasPositiveAsymptoticNorm (l : ℕ) (r : Fin 2 → ℝ) (A : Fn C) : Prop := Sub l 0 A ∧ 0 < gz l r A
def K0 (E : Cy l C) : Prop := ∀ r, Ind C r → ∀ (A B : Fn C) (j : Fin 2) (N : ℕ) (ρ : ℝ), HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B →
  (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → (∀ i, r i ^ l ^ N ≤ ρ * r i) → ∃ x : C, ∀ (σ : C →+* C) (κ : Fin 2 → ℤ_[l]) (w : ℤ),
    Iso σ → σ (E.ε N) = E.ε N → (l : ℤ_[l]) ∣ κ j - w → IsNearlyFixedQuotient r σ κ ρ A B → ‖σ x - x + w‖ ≤ ρ / r j
def Chi (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) : Prop := ∀ g (z : C) (M : ℕ), z ^ l ^ M = 1 → 𝒜.σ g z = zp z (χ g)
def TateNotNearlyCoboundary (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) (S : Set 𝒜.G) : Prop := ∀ ρ : ℝ, ρ < 1 → ∃ n₀, ∀ n ≥ n₀, ∀ x : C,
  ∃ g ∈ S, ∃ w : ℤ, (l : ℤ_[l]) ^ (n + 1) ∣ χ g - 1 - (l : ℤ_[l]) ^ n * w ∧ ρ < ‖𝒜.σ g x - x - w‖
def Far (l : ℕ) (C : Type) [NormedField C] (k : ℕ) (P : (Fin 2 → ℝ) → Prop) : Prop :=
  ∃ μ₀, ∀ μ ≥ μ₀, ∀ r, Ind C r → IsRadiusAtLevel l μ (r 0) → IsRadiusAtLevel l (μ + k) (r 1) → P r
def K1 (_E : Cy l C) : Prop := ∀ (𝒜 : Act l C) χ S, Chi 𝒜 χ → TateNotNearlyCoboundary 𝒜 χ S → ∀ (ρ : ℝ) (r₀ k : ℕ), ρ < 1 →
  Far l C k fun r => ∀ (A B : Fn C) (y y' : Fin 2 → ℤ), HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B → IsIsotypicUnderTorsion l r₀ y A → IsIsotypicUnderTorsion l r₀ y' B →
    (∀ g ∈ S, IsNearlyFixedQuotient r (𝒜.σ g) (0 : Fin 2 → ℤ_[l]) ρ A B) → ∀ j, (l : ℤ) ^ r₀ ∣ y j - y' j
def IsNonCoboundaryKummerDatum (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) (S : Set 𝒜.G) (κ : 𝒜.G → Fin 2 → ℤ_[l]) : Prop := ∃ r₀ : ℕ,
  TateNotNearlyCoboundary 𝒜 χ {g | g ∈ S ∧ ∀ j, (l : ℤ_[l]) ^ r₀ ∣ κ g j} ∧
  ∀ z : Fin 2 → ℤ, ∃ g ∈ S, ∃ j, ¬ (l : ℤ_[l]) ^ r₀ ∣ κ g j - z j * (1 - χ g)
def K2 (_E : Cy l C) : Prop := ∀ (𝒜 : Act l C) χ S κ, Chi 𝒜 χ → IsNonCoboundaryKummerDatum 𝒜 χ S κ → ∀ (ρ : ℝ) (k : ℕ), ρ < 1 →
  Far l C k fun r => ∀ A B : Fn C, HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B → ∃ g ∈ S, ¬ IsNearlyFixedQuotient r (𝒜.σ g) (κ g) ρ A B
def HasKummerDatum (𝒜 : Act l C) : Prop := ∃ χ S κ, Chi 𝒜 χ ∧ IsNonCoboundaryKummerDatum 𝒜 χ S κ ∧ ∃ (h h' : ℝ) (p q : Fn C) (a : 𝒜.G → C)
  (u u' : List (ℤ × ℤ)), (∀ w ∈ u ++ u', ¬ (l : ℤ) ∣ w.1) ∧ h + h' < 1 ∧ Sub l h p ∧ Sub l h' q ∧ (∃ T, IsPrimePowerTorsionFamily l T ∧ p T ≠ 0) ∧ (∃ T, IsPrimePowerTorsionFamily l T ∧ q T ≠ 0) ∧
  ∀ g ∈ S, ‖a g - 1‖ ≤ (l : ℝ)⁻¹ ∧ ∀ T, IsPrimePowerTorsionFamily l T → (u.map fun w => 𝒜.ψ g (mo w T)).prod * 𝒜.σ g (p T) * q T =
    a g * (u'.map fun w => 𝒜.ψ g (mo w T)).prod * PadicMonomialFunction (κ g) T * p T * 𝒜.σ g (q T)
def Act.df (𝒜 : Act l C) (g : 𝒜.G) (f : Fn C) : Fn C := fun T => 𝒜.ψ g T * 𝒜.σ g (f T) - f T
def HasNoNearlyInvariantFunction (𝒜 : Act l C) : Prop := ∀ (ρ : ℝ) (k : ℕ), ρ < 1 → 1 ≤ k →
  Far l C k fun r => ∀ f, HasPositiveAsymptoticNorm l r f → ∃ g, ρ * gz l r f < gz l r (𝒜.df g f)
def NoNearlyInvariantOfKummerDatum (_E : Cy l C) : Prop := ∀ 𝒜 : Act l C, HasKummerDatum 𝒜 → HasNoNearlyInvariantFunction 𝒜
def KummerMultiplierDatum (_E : Cy l C) : Prop := ∀ (𝒜 : Act l C) χ S (κ : 𝒜.G → Fin 2 → ℤ_[l]), Chi 𝒜 χ →
  (∀ g, 𝒜.ψ g = PadicMonomialFunction (κ g)) → IsNonCoboundaryKummerDatum 𝒜 χ S κ → HasKummerDatum 𝒜
def Cy.N (E : Cy l C) (m i : ℕ) (j : Fin 2) : BivariatePolynomial C := NewtonBasisPolynomial (fun s => E.ε m ^ s) i j
def Cy.PartialInterpolationPolynomial (E : Cy l C) (m : ℕ) (F : ℕ → Prop) (f : Fn C) : BivariatePolynomial C := ∑ i ∈ (range (l ^ m)).filter F, ∑ j ∈ range (l ^ m),
  MvPolynomial.C (E.be f m i j / (cq (E.ε m) i * cq (E.ε m) j)) * E.N m i 0 * E.N m j 1
def Cy.NormalizedRadiusPower (E : Cy l C) (μ : ℕ) (ρ : ℝ) (I : ℕ) : ℝ := ρ ^ I / ‖cq (E.ε μ) I‖
def NewtonBasisGaussNormBound (E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ μ m i (j : Fin 2), IsRadiusAtLevel l μ (r j) → μ ≤ m → i < l ^ m →
  gn r (E.N m i j) ≤ ‖cq (E.ε m) i‖ * E.NormalizedRadiusPower μ (r j) (i / l ^ (m - μ))
def RadiusLevelComparison (E : Cy l C) : Prop := ∀ (μ k : ℕ) (s s' : ℝ), 1 ≤ μ → IsRadiusAtLevel l μ (lp l (s / (l : ℝ) ^ μ)) →
  IsRadiusAtLevel l (μ + k) (lp l (s' / (l : ℝ) ^ (μ + k))) →
  (∀ m i j a, μ + k ≤ m → i < l ^ m → j < l ^ m → a ≤ μ →
    (∀ b, 1 ≤ b → b ≤ a → l ^ (m - b) ≤ i % l ^ (m - b) + j % l ^ (m - b)) →
    E.NormalizedRadiusPower μ (lp l (s / (l : ℝ) ^ μ)) (i / l ^ (m - μ)) * E.NormalizedRadiusPower (μ + k) (lp l (s' / (l : ℝ) ^ (μ + k))) (j / l ^ (m - (μ + k)))
      ≤ lp l (pp l 1 - pp l (a + 1) - 2 * a / (l : ℝ) ^ μ
        + ((k + s - s') * i - (μ + k + pp l 1 - s') * (i + j)) / (l : ℝ) ^ m)) ∧
  ∀ I J, I < l ^ μ → J < l ^ (μ + k) → l ^ (μ + k) ≤ I * l ^ k + J →
    lp l (s' - μ - k + (k + s - s') * I / (l : ℝ) ^ μ + ((I * (l : ℝ) ^ k + J) / (l : ℝ) ^ (μ + k) - 1))
      ≤ E.NormalizedRadiusPower μ (lp l (s / (l : ℝ) ^ μ)) I * E.NormalizedRadiusPower (μ + k) (lp l (s' / (l : ℝ) ^ (μ + k))) J
def TwoLevelGaussNormBound (E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ (μ k : ℕ) (P : BivariatePolynomial C), IsRadiusAtLevel l μ (r 0) → IsRadiusAtLevel l (μ + k) (r 1) →
  (∀ I < l ^ μ, ∀ J < l ^ (μ + k), I * l ^ k + J ≤ l ^ (μ + k) → ev P ![E.ε μ ^ I, E.ε (μ + k) ^ J] = 0) →
  ∀ x < l ^ μ, ∀ y < l ^ (μ + k), ev P ![E.ε μ ^ x, E.ε (μ + k) ^ y] ≠ 0 → ∃ I ≤ x, ∃ J ≤ y, l ^ (μ + k) < I * l ^ k + J ∧
    ‖ev P ![E.ε μ ^ x, E.ε (μ + k) ^ y]‖ * (E.NormalizedRadiusPower μ (r 0) I * E.NormalizedRadiusPower (μ + k) (r 1) J) ≤ gn r P
def InterpolationActionBound (E : Cy l C) : Prop := ∀ r, IsInOpenUnitSquare r → ∀ (𝒜 : Act l C) g (m : ℕ) (F : ℕ → Prop) (V : Fn C) (A η : ℝ), IsBoundedPolynomialOnRoots (l ^ m) V A →
  0 ≤ η → (∀ i < l ^ m, ∀ j < l ^ m, F i → E.be V m i j ≠ 0 → gn r (E.N m i 0) ≤ η ∧ gn r (E.N m j 1) ≤ η) →
  HasCoeffNormBound₂ (E.PartialInterpolationPolynomial m F V) A ∧ gz l r (𝒜.df g (ev (E.PartialInterpolationPolynomial m F V)) - ev (E.PartialInterpolationPolynomial m (fun _ => True) (𝒜.df g (ev (E.PartialInterpolationPolynomial m F V))))) ≤
    A * η * max (gn r (X 0 ^ l ^ m - 1 : BivariatePolynomial C)) (gn r (X 1 ^ l ^ m - 1 : BivariatePolynomial C))
def TwistedCoefficientBound (E : Cy l C) : Prop := ∀ (𝒜 : Act l C) g (m : ℕ) (F : ℕ → Prop) (V : Fn C) (t : ℝ), IsOrderOneVanishingBelowLine E V → 𝒜.MovesWithinBound V t →
  ∀ i < l ^ m, ∀ j < l ^ m, ((∀ x ≤ i, l ^ m < x + j → F x) →
      ev (E.PartialInterpolationPolynomial m F V) (E.nd m i j) = V (E.nd m i j) ∧ ‖E.be (𝒜.df g (ev (E.PartialInterpolationPolynomial m F V))) m i j‖ ≤ t) ∧
    ((∀ x ≤ i, l ^ m < x + j → ¬ F x) →
      ev (E.PartialInterpolationPolynomial m F V) (E.nd m i j) = 0 ∧ E.be (𝒜.df g (ev (E.PartialInterpolationPolynomial m F V))) m i j = 0) ∧
    ∀ U, (∀ x ≤ i, ∀ y ≤ j, ‖V (E.nd m x y)‖ ≤ U) → ‖E.be (𝒜.df g (ev (E.PartialInterpolationPolynomial m F V))) m i j‖ ≤ U
def Up (E : Cy l C) (V : Fn C) (θ e : ℝ) : Prop := ∃ ε > (0 : ℝ), ∀ m x y : ℕ, x < l ^ m → y < l ^ m →
  |x / (l : ℝ) ^ m - θ| < ε → (x + y) / (l : ℝ) ^ m - 1 < ε → ‖V (E.nd m x y)‖ ≤ e
def IsSlopeIntervalHypothesis (E : Cy l C) (V : Fn C) (t θ θ' M : ℝ) (k : ℕ) : Prop := 0 < θ ∧ θ < θ' ∧ θ' < 1 ∧ 0 < M ∧
  (∀ a D : ℕ, θ ≠ D / (l : ℝ) ^ a ∧ θ' ≠ D / (l : ℝ) ^ a) ∧ Up E V θ (M * lp l (-(k * θ))) ∧ Up E V θ' (M * lp l (-(k * θ'))) ∧
  ∃ a : ℕ, (∀ D : ℕ, D / (l : ℝ) ^ a < θ ∨ θ' < D / (l : ℝ) ^ a) ∧ t ≤ M * lp l (pp l (a + 1) - k * θ)
def SlopeIntervalEstimate (E : Cy l C) : Prop := ∀ (𝒜 : Act l C) V t θ θ' M k, IsOrderOneVanishingBelowLine E V → 𝒜.MovesWithinBound V t → IsSlopeIntervalHypothesis E V t θ θ' M k → ∀ η > (0 : ℝ),
  ∃ μ₀, ∀ μ ≥ μ₀, ∀ s s' : ℝ, IsRadiusAtLevel l μ (lp l (s / (l : ℝ) ^ μ)) → IsRadiusAtLevel l (μ + k) (lp l (s' / (l : ℝ) ^ (μ + k))) → |s - s'| ≤ η →
  ∃ m₀, ∀ m ≥ m₀, ∀ g, gz l ![lp l (s / (l : ℝ) ^ μ), lp l (s' / (l : ℝ) ^ (μ + k))]
    (𝒜.df g (ev (E.PartialInterpolationPolynomial m (fun i => θ < i / (l : ℝ) ^ m ∧ i / (l : ℝ) ^ m ≤ θ') V))) ≤ M * lp l (s' - μ - k - 3 * η)
def TT (E : Cy l C) : Prop := HasCountableNormRange C → ∀ (𝒜 : Act l C) V t θ θ' M k, HasNoNearlyInvariantFunction 𝒜 → 1 ≤ k → IsOrderOneVanishingBelowLine E V → 𝒜.MovesWithinBound V t → IsSlopeIntervalHypothesis E V t θ θ' M k →
  ∀ M' > M, ∃ ε > (0 : ℝ), ∀ m x y : ℕ, x < l ^ m → y < l ^ m → (x + y) / (l : ℝ) ^ m - 1 < ε →
    θ ≤ 1 - y / (l : ℝ) ^ m → x / (l : ℝ) ^ m ≤ θ' → ‖V (E.nd m x y)‖ ≤ M' * lp l (-(k * x / (l : ℝ) ^ m))
def NewtonWeightSumBound (E : Cy l C) : Prop := ∀ a k y i I D, y < l ^ k → i < l ^ (a + k) → D < l ^ a → I ≤ D → i ≤ I * l ^ k + y →
  ‖∑ x ∈ range (D + 1), nw (E.ε a) D x * E.qb (a + k) (x * l ^ k + y) i‖ ≤
    lp l (∑ c ∈ range a, (((D - I) / l ^ c : ℕ) : ℝ) * (l : ℝ) ^ c / (l : ℝ) ^ a)
def IsIndexBoundHypothesis (E : Cy l C) (V : Fn C) (B δ : ℝ) (p a : ℕ) : Prop := ∃ (k I y y' b : ℕ) (U : ℝ), p < a ∧ I < l ^ a ∧ l ^ (p + 1) ∣ I ∧
  y < l ^ k ∧ y' < l ^ k ∧
  max (B * lp l δ) (U * lp l ((p - 1) * (l : ℝ) ^ p / (8 * (l : ℝ) ^ a))) <
    ‖V (E.nd (a + k) (I * l ^ k + y) ((l ^ a - 1 - I) * l ^ k + y'))‖ ∧
  ∀ k' x x', x ≤ l ^ k' * ((I + l ^ p) * l ^ k + y) → x' ≤ l ^ k' * ((l ^ a - 1 - I) * l ^ k + y') →
    x + x' < l ^ (a + k + k') + l ^ (a + k + k' - b) → b ≤ a + k + k' → ‖V (E.nd (a + k + k') x x')‖ ≤ U
def D9 (E : Cy l C) : Prop := ∀ V B δ e α ω, NearSupremumData E V B δ e α 0 ω → ∀ p a, 2 ≤ p → IsIndexBoundHypothesis E V B δ p a →
  ∃ (r : ℕ) (N : ℤ), 1 ≤ r ∧ r ≤ l ^ p ∧ |N| ≤ e * (p + 4) * l ^ p ∧ ‖e * α * r - N‖ ≤ ((l : ℝ) ^ a)⁻¹
def D8 (E : Cy l C) : Prop := HasCountableNormRange C → ∀ (𝒜 : Act l C) V t B δ e α ω, HasNoNearlyInvariantFunction 𝒜 → 𝒜.MovesWithinBound V t → NearSupremumData E V B δ e α 0 ω → α ≠ 0 →
  t ≤ B * lp l (2 * δ) → ∃ p ≥ 2, ∃ a₀, ∀ a ≥ a₀, IsIndexBoundHypothesis E V B δ p a
def AlD (E : Cy l C) : Prop := HasCountableNormRange C → ∀ 𝒜 α ω ep, NodeEigenvalueCondition E 𝒜 α 0 ω → IsAdmissibleWeight ω ep → ep ≠ 0 → HasNoNearlyInvariantFunction 𝒜 → (∀ r : ℚ, α ≠ r) →
  ∀ V t, IsOrderOneVanishingBelowLine E V → 0 ≤ t → 𝒜.MovesWithinBound V t → ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ t
end PadicSections.G.CyclotomicNodeFunctions
