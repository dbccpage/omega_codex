import Gln.GaussianModel.FormsAsCovers.Cover.Base.BandProperties

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures FormsAsCovers.Close Filter Topology NumberField Real
open Grand.Limit (Divisors units)
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {Y : GaussianFoundations.Flow} {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (Y) in
def mild : Submodule ℝ (Y → ℝ) where
  carrier := {θ | ∃ M, ∀ y, |θ y| ≤ M * exp (Y.pos y / 2 - |Y.pos y|)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, l⟩ ⟨b, k⟩ => ⟨a + b, fun y => (abs_add_le ..).trans (add_mul a b _ ▸ add_le_add (l y) (k y))⟩
  smul_mem' := fun t _ ⟨a, l⟩ => ⟨|t| * a, fun y => by dsimp; grw [abs_mul, l, mul_assoc]⟩

structure Early (r : ℝ) (θ : Y → ℝ) : Prop where
  continuous : Continuous θ
  mem : θ ∈ mild Y
  zero {y} : Y.pos y ≤ r → θ y = 0

variable (Fr : DegOne (Fld n) → Y) (c : P → Chain n)

def leg (𝔭 : Place (Fld n)) (p : P) : ℝ := (c p).zFin 𝔭 * step 𝔭

def special (𝔭 : Place (Fld n)) : P → ℝ := leg c 𝔭 ⊓ leg (fun p => (c p).fieldMirror) 𝔭

structure IsSized (a b : ℝ) (u : P → ℝ) : Prop where
  mem : u ∈ units P
  le : ∃ v ∈ units P, ∀ p, |u p| ≤ v p + a * (c p).z + b * (c p).mirror.z

structure AreFibres (𝔭 : Place (Fld n)) (𝓛 : Submodule ℚ ((P → ℝ) × ℝ)) : Prop where
  countable : Countable 𝓛
  mem : (leg c 𝔭, step 𝔭) ∈ 𝓛
  unit {J} : J ∈ 𝓛 → (fun p => J.1 p - J.2 * ((c p).z / fdeg n)) ∈ units P
  below {J} : J ∈ 𝓛 → Tests.Below J.1 (leg c 𝔭)
  inf {J J'} : J ∈ 𝓛 → J' ∈ 𝓛 → ∃ a ≤ min J.2 J'.2, (J.1 ⊓ J'.1, a) ∈ 𝓛

structure Graphs where
  order : P → (Y → ℝ) →ₗ[ℝ] ℝ
  nonneg (p) {θ : Y → ℝ} : θ ∈ mild Y → 0 ≤ θ → 0 ≤ order p θ
  plain (p) {W : ℝ → ℝ} : Continuous W → W ∘ Y.pos ∈ mild Y → order p (W ∘ Y.pos) = band (c p) (turn n W)
  dense {ψ : Y → ℝ} : Window (3 / 4) 0 ψ → ∀ ε > 0, ∃ θ, Early (-1) θ ∧ (∀ y, |Y.pos y| ≤ 1 → |θ y - ψ y| ≤ ε) ∧ ∃ M > 0, ∀ j : ℤ,
    ∃ u, IsSized c (M * exp (-j)) M u ∧ ∀ p, IsFinite (c p) → order p (Y.shift (Y.real j) θ) = u p
  fibres : Place (Fld n) → Submodule ℚ ((P → ℝ) × ℝ)
  areFibres (𝔭) : AreFibres c 𝔭 (fibres 𝔭)
  weight : Place (Fld n) → (Y → ℝ) → ℝ
  weight_near (M : ℝ) : ∀ ε > 0, ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ ψ, Profile ψ → (∀ y, ψ y ≤ M) → Early 1 ψ →
    |weight v.1 ψ - log (pnorm v.1) / pnorm v.1 * classMean ψ (Fr v)| ≤ log (pnorm v.1) / pnorm v.1 * ε
  squeeze (𝔭) {σ : Y} {ψ : Y → ℝ} : Profile ψ → Early (Y.pos σ + 1) ψ → ∀ δ > 0, ∃ J ∈ fibres 𝔭, ∃ J' ∈ fibres 𝔭,
    (∀ a ∈ ({J.2, J'.2} : Set ℝ), |a - fdeg n * exp (-Y.pos σ) * weight 𝔭 fun y => ψ (y * σ)| ≤ δ) ∧
      ∃ φ k, Profile φ ∧ 0 < φ σ ∧ ∀ p, 0 < leg c 𝔭 p → k * leg c 𝔭 p < order p φ → J.1 p ≤ order p ψ ∧ order p ψ ≤ J'.1 p

def IsThetaClass (E : P → ℝ) (b : ℝ) : Prop := 0 ≤ E ∧ 0 ≤ b ∧ ∃ a ≥ 0, (fun p => E p - (a * (c p).z + b * (c p).mirror.z)) ∈ units P

structure HasThetaClasses (order : P → (Y → ℝ) →ₗ[ℝ] ℝ) : Prop where
  near {ψ : Y → ℝ} : Profile ψ → ∀ ε > 0, ∃ E e b b', IsThetaClass c E b ∧ IsThetaClass c e b' ∧ |b - ∫ y, ψ y| ≤ ε ∧ b' ≤ ε ∧ ∃ θ ∈ mild Y,
    ∀ p, (c p).z = 0 → e p = order p θ ∧ order p ψ ≤ E p ∧ E p ≤ order p ψ + e p
  wide {ψ : Y → ℝ} : ψ ∈ mild Y → ∃ E b, IsThetaClass c E b ∧ ∃ θ ∈ mild Y, ∀ p, (c p).z = 0 → E p = order p θ ∧ order p ψ ≤ E p

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}

structure Bands (R : Integers.Realisation N L') (Γ : LanglandsGroupTheory.Labels N (Fld n)) (S : Finset (Place (Fld n))) (Fr : DegOne (Fld n) → flow Γ) (c : P → Chain n)
    extends Graphs Fr c where
  legs : Set (Fibre R n)
  profiles : AddSubmonoid (flow Γ → ℝ)
  countable : legs.Countable ∧ Countable profiles
  good : ∀ J ∈ legs, J.prime ∉ S
  supply : IsDenseProfileMonoid profiles
  enough : (FormsAsCovers.Cover.boxes R Γ).Enough S legs profiles
  base : Period.Base ((FormsAsCovers.Cover.boxes R Γ).only legs) (total P) profiles
  orders : HasOrders c order base
  obeys : GraphMeasures.Obeys ((FormsAsCovers.Cover.boxes R Γ).only legs) profiles c order base.fibre ⊤
  slack (j : ℕ) : ∃ W, Late 2 W ∧ base.slack j = 2 • (W ∘ (flow Γ).pos) ∧ ∀ t, W t ≤ 1 / (j + 1) * exp (-|t| / 8)
  thin : ∃ Θ ∈ mild (flow Γ), 0 ≤ Θ ∧ (∃ u ∈ units P, ∀ p, (c p).z = 0 → order p Θ = max (u p) 0) ∧ ∀ (j : ℕ) y, -j ≤ (flow Γ).pos y → base.slack j y ≤ 2 / (j + 1) * Θ y
  above {θ : flow Γ → ℝ} : θ ∈ weightDominated _ 2 → Continuous θ → ∀ ε > 0, ∃ u ∈ units P, ∃ a, |a - ∫ y, θ y| ≤ ε ∧
    ∀ p, (c p).z = 0 → order p θ ≤ u p + a * (c p).mirror.z ∧ (0 < (c p).mirror.z → u p + a * (c p).mirror.z = 0)
  thetas : HasThetaClasses c order
  flat (J : legs) : (fun p => base.fibre J p - (c p).z / fdeg n) ∈ units P

end FormsAsCovers.Summit.Cover
