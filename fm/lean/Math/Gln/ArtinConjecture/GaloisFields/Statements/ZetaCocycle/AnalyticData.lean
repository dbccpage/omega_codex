import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.MainTheorem
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGalois.Z
def hm {N : ℕ} (x : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => ((x a b + x b a) / 2 : ℝ) + I * ((x a b - x b a) / 2 : ℝ)
def un {N : ℕ} (m : Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℝ := fun a b => (m a b).re + (m a b).im
structure Setup (K : Type) [Field K] [NumberField K] (N : ℕ) where
  pos : 0 < N
  Φ : Finset (K →+* ℂ)
  typ : ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ
  k : (K →+* ℂ) → Fin N → ℤ
  anti : ∀ σ, StrictAnti (k σ)
  crit : ∀ σ i, 1 ≤ k σ i ↔ σ ∈ Φ
  d : (K →+* ℂ) → ℕ
  ξ : ∀ σ, GL (Fin N) ℂ →* Matrix (Fin (d σ)) (Fin (d σ)) ℂ
  hw : ∀ σ, ∃ ξ' : GL (Fin N) ℂ →* Matrix (Fin (d σ)) (Fin (d σ)) ℂ, (∀ g, ξ' g = (ξ σ g⁻¹)ᵀ) ∧
    IsHighestWeightRep₂ (fun i => k σ i + i.val) ξ'
  U : Subgroup (FiniteAdelicGeneralLinear₂ K N)
  opn : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))
  cptU : IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N))
  neat : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), a⁻¹ * iK K N g * a ∈ U → IsOfFinOrder g → g = 1
  q : ℕ
  q' : ℕ
  b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ Φ × Fin N × Fin N
  b₂ : Unit ⊕ Fin q' ⊕ (Φ × Fin N × Fin N) ⊕ Fin q ≃ (Φ × Fin N × Fin N) ⊕ (Φ × Fin N × Fin N)
namespace Setup
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
abbrev ι : Type := X.Φ × Fin N × Fin N
abbrev H : Type := X.Φ → Fin N → Fin N → ℝ
abbrev δ : Type := ∀ σ, Fin (X.d σ)
def cone : Set X.H := {x | ∀ σ, (hm (x σ)).PosDef}
def act (g : GL (Fin N) K) (x : X.H) : X.H := fun σ => un (g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ)
def detProduct₂ (x : X.H) : ℝ := ∏ σ, (hm (x σ)).det.re
def dlog (x v : X.H) : ℂ := ∑ σ, ((hm (x σ))⁻¹ * hm (v σ)).trace
def e (i : X.ι) : X.H := fun σ a b => if (σ, a, b) = i then 1 else 0
def tensorRepMatrix (y : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : Matrix X.δ X.δ ℂ := Matrix.of fun a b =>
  ∏ σ, if h : (y σ).det ≠ 0 then X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) (a σ) (b σ) else 0
def ρ (dual : Bool) (g : GL (Fin N) K) : Matrix X.δ X.δ ℂ :=
  if dual then (X.tensorRepMatrix fun σ => g⁻¹.val.map σ)ᵀ else X.tensorRepMatrix fun σ => g.val.map σ
abbrev ValuedDifferentialForm (n : ℕ) : Type := X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)
structure Closed (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ dual g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0
  closed : ∀ a, ∀ x ∈ X.cone, extDeriv (η · a) x = 0
  cpt : ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, η x a ≠ 0 →
    ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u
abbrev Z : Type := X.H × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
instance : MeasurableSpace (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⊤
def μ : Measure X.Z := (volume : Measure X.H).prod Measure.count
def IsStrictFundamentalDomain (D : Set X.Z) : Prop := MeasurableSet D ∧ (∀ z ∈ D, z.1 ∈ X.cone) ∧
  ∀ z : X.Z, z.1 ∈ X.cone → ∃! g : GL (Fin N) K, (X.act g z.1, iK K N g • z.2) ∈ D
def adet (a : FiniteAdelicGeneralLinear₂ K N) : ℝ := ∏ᶠ w : RamanujanSelberg.Pl K, ‖(cpt w a).val.det‖
def m (z : X.Z) : ℝ := X.detProduct₂ z.1 * adet z.2.out
def slab (D : Set X.Z) : Set X.Z := {z ∈ D | 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1}
def top (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : ℂ :=
  ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), let v := fun j => X.e (X.b₀ (τ j))
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x (v (.inl ())) * (α (fun i => v (.inr (.inl i))) ⬝ᵥ β fun i => v (.inr (.inr i)))
def pair (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) : ℂ := ∫ z in X.slab D, X.top z.1 (η' z.1 z.2.out) (η z.1 z.2.out) ∂X.μ
def u (x x' : X.H) (l : GL (Fin N) K) (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ := hm (x' σ) * (l.val.map σ.1)ᴴ * (hm (x σ))⁻¹
def du (x x' : X.H) (l : GL (Fin N) K) (v : X.H × X.H) (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ :=
  hm (v.2 σ) * (l.val.map σ.1)ᴴ * (hm (x σ))⁻¹ - X.u x x' l σ * hm (v.1 σ) * (hm (x σ))⁻¹
def Q (x x' : X.H) (l : GL (Fin N) K) : Matrix X.δ X.δ ℂ :=
  (∏ σ : X.Φ, (X.u x x' l σ).det ^ (-(N : ℤ))) •
  X.tensorRepMatrix fun σ => if h : σ ∈ X.Φ then (X.u x x' l ⟨σ, h⟩)⁻¹ else l.val.map σ
def ker (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : ℂ :=
  ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
  ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q),
    let v : _ → X.H × X.H := fun j => Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (X.b₂ (τ j))
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x (v (.inl ())).1 *
      (Matrix.of fun i j : X.ι => X.du x x' l (v (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
      (α (fun i => (v (.inr (.inl i))).1) ⬝ᵥ X.Q x x' l *ᵥ β fun i => (v (.inr (.inr (.inr i)))).2)
abbrev Test : Type := Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ
def itg (φ : Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ) (z : X.Z × X.Z) : ℂ :=
  ((X.m z.2 / X.m z.1 : ℝ) : ℂ) ^ s *
    ∑' l : GL (Fin N) K, φ (z.1.2.out⁻¹ * iK K N l * z.2.2.out).val * X.ker z.1.1 z.2.1 l (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out)
def ZetaIntegral (D : Set X.Z) (φ : Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ) : ℂ :=
  ∫ z in X.slab D ×ˢ D, X.itg φ η' η s z ∂X.μ.prod X.μ
def KernelIntegral₂ (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ) : ℂ := ∫ z in X.slab D,
  (∫ x' in X.cone, ((X.detProduct₂ x' / X.detProduct₂ z.1 : ℝ) : ℂ) ^ s * X.ker z.1 x' 1 (η' z.1 z.2.out) (η x' z.2.out)) ∂X.μ
def IsTest (φ : Test (K := K) (N := N)) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ ∧
  ∀ u ∈ X.U, ∀ y, φ (y * u.val) = φ y ∧ φ (u.val * y) = φ y
def conv (φ : Test (K := K) (N := N)) (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) {n : ℕ} (η : X.ValuedDifferentialForm n) : X.ValuedDifferentialForm n :=
  fun x a => ∑ᶠ (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (_ : DoubleCoset.mk X.U X.U g.out = c),
    φ g.out.val • η x (a * g.out)
def gam (s : ℂ) : ℂ := ∏ σ : X.Φ, (2 * Real.pi * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + (X.k σ i : ℤ))
end Setup
def ForallSetupsDomainsForms (P : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), Set X.Z → X.ValuedDifferentialForm X.q' → X.ValuedDifferentialForm X.q → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D η' η, X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η →
    P K N X D η' η
def S0 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), (∃ D, X.IsStrictFundamentalDomain D) ∧
  ∀ φ c n (η : X.ValuedDifferentialForm n), X.IsTest φ → X.Closed false η → X.Closed false (X.conv φ c η)
def S1 : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ →
  (∀ s, IntegrableOn (X.itg φ η' η s) (X.slab D ×ˢ D) (X.μ.prod X.μ)) ∧ Differentiable ℂ (X.ZetaIntegral D φ η' η)
def S2 : Prop := ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∃ r : ℝ, ∀ s : ℂ, r < s.re →
  HasSum (fun c => (Setup.adet c.out : ℂ) ^ s * X.KernelIntegral₂ D η' (X.conv φ c η) s) (X.ZetaIntegral D φ η' η s)
def S3 : Prop := AutZ.ArchimedeanIntegralFormula → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Φ : Finset (K →+* ℂ)) (q q' : ℕ) b₀ b₂,
  ∃ ε : ℤˣ, ∀ X : Setup K N, X.Φ = Φ → X.q = q → X.q' = q' →
    HEq X.b₀ (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ Φ × Fin N × Fin N) →
    HEq X.b₂ (b₂ : Unit ⊕ Fin q' ⊕ (Φ × Fin N × Fin N) ⊕ Fin q ≃ (Φ × Fin N × Fin N) ⊕ (Φ × Fin N × Fin N)) →
    ∃ r : ℝ, ∀ D η' η, X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η → ∀ s : ℂ, r < s.re →
      X.KernelIntegral₂ D η' η s = ((ε : ℤ) : ℂ) * X.gam s * X.pair D η' η
def P4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Φ : Finset (K →+* ℂ)) (q q' : ℕ) b₀ b₂,
  ∃ ε : ℤˣ, ∀ X : Setup K N, X.Φ = Φ → X.q = q → X.q' = q' →
    HEq X.b₀ (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ Φ × Fin N × Fin N) →
    HEq X.b₂ (b₂ : Unit ⊕ Fin q' ⊕ (Φ × Fin N × Fin N) ⊕ Fin q ≃ (Φ × Fin N × Fin N) ⊕ (Φ × Fin N × Fin N)) →
    ∀ D η' η φ, X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η → X.IsTest φ →
      Differentiable ℂ (X.ZetaIntegral D φ η' η) ∧ ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∃ z,
        HasSum (fun c => (Setup.adet c.out : ℂ) ^ s * X.pair D η' (X.conv φ c η)) z ∧
        X.ZetaIntegral D φ η' η s = ((ε : ℤ) : ℂ) * X.gam s * z
def P4J : Prop := AutZ.ArchimedeanIntegralFormula → S0 → S1 → S2 → S3 → P4
end ArtinGalois.Z
