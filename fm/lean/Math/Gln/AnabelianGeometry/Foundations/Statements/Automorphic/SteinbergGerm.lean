import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.Sk
abbrev G (K : Type) [Field K] := GL (Fin 2) K
section W
variable {K : Type} [Field K]
def mk (A : Matrix (Fin 2) (Fin 2) K) : G K := if h : A.det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero A h else 1
def an (y : Kˣ) : G K := mk !![y, 0; 0, 1]
def nb (b : K) : G K := mk !![1, b; 0, 1]
def wy : G K := mk !![0, 1; -1, 0]
def HasEntryOrders (ν : AbsoluteValue K ℝ) (q : ℕ) (n i j : ℤ) (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ν (A 0 0) ≤ (q : ℝ) ^ (-n) ∧ ν (A 0 1) ≤ (q : ℝ) ^ (-i) ∧ ν (A 1 0) ≤ (q : ℝ) ^ (-j) ∧ ν (A 1 1) ≤ (q : ℝ) ^ (-n)
end W
structure KirillovModel₂ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  ν : AbsoluteValue K ℝ
  q : ℕ
  ϖ : Kˣ
  ψ : AddChar K ℂ
  ρ : G K →* (X ≃ₗᵢ[ℂ] X)
  la : X →ₗ[ℂ] ℂ
  ω : Kˣ →* ℂˣ
  lf : IsNonarchimedean ν ∧ 1 < q ∧ ν ϖ = (q : ℝ)⁻¹ ∧ (∀ y : Kˣ, ∃ n : ℤ, ν y = (q : ℝ) ^ n) ∧
    ∃ R : Finset K, R.card = q ∧ (∀ r ∈ R, ν r ≤ 1) ∧ ∀ b, ν b ≤ 1 → ∃! r, r ∈ R ∧ ν (b - r) < 1
  ps : ψ ≠ 1 ∧ ∃ ε > (0 : ℝ), ∀ b, ν b < ε → ψ b = 1
  sm : (∀ x, ∃ n : ℕ, ∀ g : G K, HasEntryOrders ν q n n n (g.1 - 1) → ρ g x = x) ∧ ∀ n : ℕ, ∃ T : Finset X, ∀ x,
    (∀ g : G K, HasEntryOrders ν q (n + 1) (n + 1) (n + 1) (g.1 - 1) → ρ g x = x) → x ∈ Submodule.span ℂ (T : Set X)
  si : la ≠ 0 ∧ ∀ x ≠ (0 : X), Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤
  wh : ∀ x, (∀ b, la (ρ (nb b) x) = ψ b * la x) ∧ ((∀ y, la (ρ (an y) x) = 0) → x = 0) ∧ ∀ z : Kˣ, ρ (mk ((z : K) • 1)) x = (ω z : ℂ) • x
section D
variable {K X : Type} [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X)
def KirillovModel₂.c (x : X) (y : Kˣ) : ℂ := P.la (P.ρ (an y) x)
def KirillovModel₂.HoldsNearZero (p : Kˣ → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ y : Kˣ, P.ν y < ε → p y
def KirillovModel₂.IsExponent₂ (κ : Kˣ →* ℂˣ) : Prop := ∃ x, P.HoldsNearZero fun y => P.c x y = κ y * (Real.sqrt (P.ν y) : ℝ)
def KirillovModel₂.IsSupercuspidal : Prop := ∀ x, P.HoldsNearZero fun y => P.c x y = 0
def KirillovModel₂.IsClosedUnderConjugation : Prop := ∀ x, ∃ x', ∀ y, P.c x' y = P.ω y * star (P.c x (-y))
def KirillovModel₂.IsInvariantUnderAutomorphism (σ : K ≃+* K) : Prop := (∀ b, P.ν (σ b) = P.ν b ∧ P.ψ (σ b) = P.ψ b) ∧ ∃ s : X ≃ₗ[ℂ] X, ∀ x, P.la (s x) = P.la x ∧
  ∀ g : G K, s (P.ρ g x) = P.ρ (GeneralLinearGroup.map (σ : K →+* K) g) (s x)
def KirillovModel₂.H (n i j : ℤ) (u : G K) : Prop := u.1.det = 1 ∧ HasEntryOrders P.ν P.q n i j (u.1 - 1)
def KirillovModel₂.HasEllipticStratum : Prop := ∃ x ≠ (0 : X), ∃ (n i : ℤ) (A : Matrix (Fin 2) (Fin 2) K), 1 ≤ n ∧ (i = n ∨ i = n - 1) ∧ A.trace = 0 ∧
  (∀ u, P.H n i n u → P.ρ u x = P.ψ (A * (u.1 - 1)).trace • x) ∧ (∀ Y Y', HasEntryOrders P.ν P.q n i n Y → HasEntryOrders P.ν P.q n i n Y' → P.ψ (A * Y * Y').trace = 1) ∧
  (∀ z, P.ν A.det ≤ P.ν (A.det + z ^ 2)) ∧ ∀ A' : Matrix (Fin 2) (Fin 2) K, A'.trace = 0 →
    (∀ Y, Y.trace = 0 → HasEntryOrders P.ν P.q n i n Y → P.ψ ((A' - A) * Y).trace = 1) → P.ν (A'.det - A.det) < P.ν A.det
def KirillovModel₂.D0 : Prop := (∃ x ≠ (0 : X), ∀ u, P.H 1 1 1 u → P.ρ u x = x) ∧ ∀ x, (∀ u, P.H 1 0 1 u → P.ρ u x = x) → x = 0
def KirillovModel₂.IsBiquadraticPair (σ τ : K ≃+* K) : Prop := P.ν 2 = 1 ∧ P.IsInvariantUnderAutomorphism σ ∧ P.IsInvariantUnderAutomorphism τ ∧ σ P.ϖ = -P.ϖ ∧ τ P.ϖ = P.ϖ ∧ (∀ b, τ (τ b) = b) ∧
  (∀ b, P.ν b ≤ 1 → P.ν (σ b - b) < 1) ∧ ∃ b, P.ν b ≤ 1 ∧ P.ν (τ b - b) = 1
def KirillovModel₂.IsScalarOnGerm (y₀ : Kˣ) (μ : ℂ) (x : X) : Prop := P.HoldsNearZero fun y => P.c x (y₀ * y) = μ * P.c x y
def KirillovModel₂.SpecialLinearOrbitSpan (x₀ : X) : Submodule ℂ X := Submodule.span ℂ {x | ∃ u : G K, u.1.det = 1 ∧ x = P.ρ u x₀}
def KirillovModel₂.nu (κ : Kˣ →* ℂˣ) (y : Kˣ) : ℂ := (κ y : ℂ) ^ 2 / P.ω y / (‖(κ y : ℂ)‖ ^ 2 : ℝ)
def KirillovModel₂.IsUnitarySmoothCharacter (χ : Kˣ →* ℂˣ) : Prop := (∀ y, ‖(χ y : ℂ)‖ = 1) ∧ ∃ ε > (0 : ℝ), ∀ y : Kˣ, P.ν (y - 1) < ε → χ y = 1
def KirillovModel₂.IsLocalZetaIntegral (x : X) (χ : Kˣ →* ℂˣ) (f : RatFunc ℂ) : Prop := (∀ y u : Kˣ, P.ν u = 1 → P.c x (y * u) * χ u = P.c x y) ∧
  ∀ T : ℂ, T ≠ 0 → ‖T‖ ≤ 1 → f.denom.eval T ≠ 0 ∧ HasSum (fun n : ℤ => P.c x (P.ϖ ^ n) * χ (P.ϖ ^ n) * T ^ n) (f.eval (RingHom.id ℂ) T)
def KirillovModel₂.IsLocalGammaFactor (χ : Kˣ →* ℂˣ) (γ : RatFunc ℂ) : Prop := γ ≠ 0 ∧ ∀ x f f', P.IsLocalZetaIntegral x χ f → P.IsLocalZetaIntegral (P.ρ wy x) (χ * P.ω)⁻¹ f' →
  {T : ℂ | f'.eval (RingHom.id ℂ) T⁻¹ ≠ (γ * f).eval (RingHom.id ℂ) T}.Finite
end D
def K1 : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), P.IsUnitarySmoothCharacter P.ω ∧ (¬ P.IsSupercuspidal → ∃ κ, P.IsExponent₂ κ) ∧ {κ | P.IsExponent₂ κ}.Finite ∧ (∀ κ, P.IsExponent₂ κ → ‖(κ P.ϖ : ℂ)‖ ^ 2 < P.q ∧
    ∃ ε > (0 : ℝ), ∀ y : Kˣ, P.ν (y - 1) < ε → κ y = 1) ∧ (∃ T : Finset X, ∀ x, ∃ x' ∈ Submodule.span ℂ (T : Set X), P.HoldsNearZero fun y => P.c x y = P.c x' y) ∧
  (∀ x, ∃ C : ℝ, ∀ y : Kˣ, C < P.ν y → P.c x y = 0) ∧ ∀ ε > (0 : ℝ), ε < 1 → ∃ x, ∀ y : Kˣ, P.c x y = if P.ν (y - 1) < ε then 1 else 0
def K2 : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), P.ν 2 = 1 → P.IsSupercuspidal → P.HasEllipticStratum ∨ P.D0
def K3 : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ σ τ, P.IsBiquadraticPair σ τ → ¬ P.HasEllipticStratum
def K4 : Prop := ∀ (k : Type) [Field k] [Fintype k] (τ : k ≃+* k) (ψ : AddChar k ℂ) (ρ : G k →* Module.End ℂ (kˣ → ℂ)), τ ≠ RingEquiv.refl k →
  (∀ b, τ (τ b) = b ∧ ψ (τ b) = ψ b) → ψ ≠ 1 → (∀ f y, (∀ z, ρ (an z) f y = f (y * z)) ∧ ∀ b, ρ (nb b) f y = ψ (y * b) * f y) →
  ¬ ∀ g f, ρ (GeneralLinearGroup.map (τ : k →+* k) g) (fun y => f (Units.map (τ : k →* k) y)) = fun y => ρ g f (Units.map (τ : k →* k) y)
def BiquadraticNotDepthZero : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ σ τ, P.IsBiquadraticPair σ τ → ¬ P.D0
def KirillovModelCharacterExists : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ σ τ, P.IsBiquadraticPair σ τ → ∃ κ, P.IsExponent₂ κ
def ScalarGermIsSteinberg : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ κ (y₀ : Kˣ) μ, P.IsClosedUnderConjugation → P.IsExponent₂ κ → ((∀ y, P.nu κ y = 1) ∨ ¬ IsOfFinOrder (P.nu κ P.ϖ)) → P.ν y₀ < 1 →
  (∀ x, P.IsScalarOnGerm y₀ μ x) → μ ^ 2 = P.ω y₀ * (P.ν y₀ : ℝ) ^ 2
def K7 : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ x₀ ≠ (0 : X), (∀ y₀ μ, (∀ x ∈ P.SpecialLinearOrbitSpan x₀, P.IsScalarOnGerm y₀ μ x) → ∀ x, P.IsScalarOnGerm y₀ μ x) ∧
  ((∀ x ∈ P.SpecialLinearOrbitSpan x₀, P.HoldsNearZero fun y => P.c x y = 0) → P.IsSupercuspidal)
def K6 : Prop := ∀ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X), ∀ χ, P.IsUnitarySmoothCharacter χ → (∃ x, P.IsLocalZetaIntegral x χ 1) ∧ (∀ x, (∀ y u : Kˣ, P.ν u = 1 → P.c x (y * u) * χ u = P.c x y) →
    ∃ f f', P.IsLocalZetaIntegral x χ f ∧ P.IsLocalZetaIntegral (P.ρ wy x) (χ * P.ω)⁻¹ f') ∧ ∀ γ, P.IsLocalGammaFactor χ γ → ∀ T : ℂ, 1 ≤ ‖T‖ → γ.denom.eval T ≠ 0 ∧
    (γ.num.eval T = 0 ↔ ∃ κ, P.IsExponent₂ κ ∧ (∀ u : Kˣ, P.ν u = 1 → κ u * χ u = 1) ∧ (κ P.ϖ * χ P.ϖ : ℂ) * T = (Real.sqrt P.q : ℝ))
end PadicSections.G.Sk
