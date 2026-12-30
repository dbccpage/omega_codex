import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.Z
namespace Setup
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
structure Closed0 (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ dual g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0
  closed : ∀ a, ∀ x ∈ X.cone, extDeriv (η · a) x = 0
abbrev SimplexChains (n : ℕ) : Type := FiniteAdelicGeneralLinear₂ K N × (Fin (n + 1) → X.H) →₀ (X.δ → ℂ)
def Cycle (dual : Bool) {n : ℕ} (z : X.SimplexChains n) : Prop := (∀ c ∈ z.support, ∀ i, c.2 i ∈ X.cone) ∧
  ∀ F : FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H) → X.δ → ℂ, 0 < n → (∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
    F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!dual) g *ᵥ F a y) →
    (z.sum fun c v => ∑ i : Fin (n + 1), (-1) ^ i.val * (F c.1 (c.2 ∘ i.succAbove) ⬝ᵥ v)) = 0
def simp (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
def pt {n : ℕ} (x : Fin (n + 1) → X.H) (t : Fin n → ℝ) : X.H := x 0 + ∑ i, t i • (x i.succ - x 0)
def simplexChainIntegral {n : ℕ} (β : X.ValuedDifferentialForm n) (z : X.SimplexChains n) : ℂ :=
  z.sum fun c v => ∫ t in simp n, β (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ v
def PD' (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (z' : X.SimplexChains X.q) : Prop :=
  X.Cycle true z' ∧ ∀ β, X.Closed0 false β → X.pair D η' β = X.simplexChainIntegral β z'
def IsPoincareDual (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) (z : X.SimplexChains X.q') : Prop :=
  X.Cycle false z ∧ ∀ β, X.Closed0 true β → X.pair D β η = X.simplexChainIntegral β z
def cell (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Test (K := K) (N := N)) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H))
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∫ t in simp X.q, ∫ t' in simp X.q', ∫ r in Set.Ioi (0 : ℝ), ∑' l : GL (Fin N) K,
    let x := X.pt c'.2 t; let x' := r • X.pt c.2 t'
    let w : X.ι → X.H × X.H := fun i => Sum.elim (fun j => (c'.2 j.succ - c'.2 0, 0))
      (Sum.elim (fun j => (0, r • (c.2 j.succ - c.2 0))) fun _ => (0, X.pt c.2 t')) (b i)
    φ (c'.1⁻¹ * iK K N l * c.1).val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v)
def productChainIntegral (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Test (K := K) (N := N)) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') : ℂ :=
  z'.sum fun c' v' => z.sum fun c v => X.cell b φ c' c v' v
def IsPol (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) : Prop := ∀ σ, Continuous (P σ) ∧
  ∀ g : GL (Fin N) ℂ, P σ g.val = if σ ∈ X.Φ then g.val.det ^ (-(N : ℤ)) • X.ξ σ g⁻¹ else X.ξ σ g
def form (x x' : X.H) : Matrix X.ι X.ι ℂ := Matrix.of fun i j =>
  if i.1 = j.1 then hm (x' i.1) i.2.2 j.2.2 * (hm (x i.1))⁻¹ j.2.1 i.2.1 else 0
def frac (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) : ArtinSoluble.Z.K.Frac X.ι := fun l u =>
  ∑ᶠ (k : Matrix (Fin N) (Fin N) K) (_ : ∀ i : X.ι, l i = i.1.1 (k i.2.1 i.2.2)),
    φ (a⁻¹.val * k.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) * (v' ⬝ᵥ (Matrix.of fun s t : X.δ => ∏ σ, P σ
      (if h : σ ∈ X.Φ then Matrix.of fun i j => u (⟨σ, h⟩, j, i) else k.map σ) (s σ) (t σ)) *ᵥ v)
def vx {n : ℕ} (x : Fin (n + 1) → X.H) (i : ℕ) : X.H := if h : i < n + 1 then x ⟨i, h⟩ else 0
def shuffleCocycle (o : X.ι ≃ Fin (X.q + X.q' + 1)) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Test (K := K) (N := N)) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') : ℂ :=
  z'.sum fun c' v' => z.sum fun c v => ∑ A ∈ Finset.powersetCard X.q (Finset.range (X.q + X.q')),
    (-1) ^ ((Finset.range (X.q + X.q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
    ArtinSoluble.Z.K.gauss (fun i => X.form (X.vx c'.2 (A.filter (· < (o i).val)).card)
      (X.vx c.2 ((o i).val - (A.filter (· < (o i).val)).card))) (X.frac P φ c'.1 c.1 v' v)
end Setup
def Fix {K : Type} [Field K] [NumberField K] {N : ℕ} (X X' : Setup K N) : Prop :=
  X.Φ = X'.Φ ∧ X.q = X'.q ∧ X.q' = X'.q' ∧ HEq X.b₀ X'.b₀ ∧ HEq X.b₂ X'.b₂
def DualCycleIntegral : Prop := S1 → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀', ∃ ε : ℤˣ,
  ∀ (X : Setup K N) b, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) → ∀ D η' η z' z φ, X.IsStrictFundamentalDomain D →
    X.Closed true η' → X.Closed false η → X.PD' D η' z' → X.IsPoincareDual D η z → X.IsTest φ →
    X.ZetaIntegral D φ η' η 0 = ((ε : ℤ) : ℂ) * X.productChainIntegral b φ z' z
def LinearConeReplacement : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀' o₀, ∃ ε : ℤˣ,
  ∀ (X : Setup K N) b o, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) →
    HEq o (o₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) → (∃ P, X.IsPol P) ∧ ∀ P z' z φ, X.IsPol P → X.Cycle true z' →
    X.Cycle false z → X.IsTest φ → X.productChainIntegral b φ z' z = ((ε : ℤ) : ℂ) * X.shuffleCocycle o P φ z' z
def PoincareDualsExist : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => (∃ z', X.PD' D η' z') ∧ ∃ z, X.IsPoincareDual D η z
end ArtinGalois.Z
