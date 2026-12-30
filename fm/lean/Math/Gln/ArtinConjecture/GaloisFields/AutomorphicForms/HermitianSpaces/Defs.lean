import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K
open scoped ComplexOrder Real Classical
namespace ArtinGalois.T

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] (n : Type) [Fintype n] [DecidableEq n]
  (X : CMTypeData k p)

structure TChart where
  Λ : Submodule (𝓞 k) (n → k)
  H₀ : Matrix (n × X.Φ) (n × X.Φ) ℂ
  θ : (n × X.Φ → ℂ) → ℂ

def IsLattice (Λ : Submodule (𝓞 k) (n → k)) : Prop :=
  Λ.FG ∧ Submodule.span k (Λ : Set (n → k)) = ⊤

def cLat (Λ : Submodule (𝓞 k) (n → k)) : Submodule ℤ (n × X.Φ → ℂ) :=
  (Λ.toAddSubgroup.map (emb (n := n) X.Φ)).toIntSubmodule

variable {n X}

def IsChart (i : TChart n X) : Prop :=
  IsLattice n i.Λ ∧ IsPol (cLat n X i.Λ) i.H₀ ∧ IsInt X.ι (cLat n X i.Λ) i.H₀ i.θ

def AtZero (i : TChart n X) : Prop := IsChart i ∧ ‖X.ι (i.θ 0)‖ = 1

def gen (s : List (TChart n X)) : Set (n × X.Φ → ℂ) := {z | ∀ i ∈ s, i.θ z ≠ 0}

variable (n X) in
abbrev Coch : Type := List (TChart n X) → (n × X.Φ → ℂ) → ℂ

def dC (f : Coch n X) : Coch n X := fun s z => if z ∈ gen s ∧ ∀ i ∈ s, IsChart i then cob f s z else 0

variable (n) in
structure Herm (X : CMTypeData k p) where
  c : k ≃+* k
  conj : ∀ (σ : k →+* ℂ) (x : k), σ (c x) = star (σ x)
  A : Matrix n n k
  isHerm : ∀ i j, c (A j i) = A i j
  nondeg : A.det ≠ 0
  β : k
  β_odd : c β = -β
  β_pos : ∀ σ ∈ X.Φ, 0 < (2 * Complex.I * σ β).re

namespace Herm
variable (W : Herm n X)

def h (x y : n → k) : k := ∑ i, ∑ j, x i * W.A i j * W.c (y j)

def pair (x y : n → k) : ℚ := Algebra.trace ℚ k (W.β * W.h x y)

def H : Matrix (n × X.Φ) (n × X.Φ) ℂ := fun a b =>
  if a.2 = b.2 then 2 * Complex.I * a.2.1 W.β * a.2.1 (W.A a.1 b.1) else 0

def index : ℕ := sSup {d | ∃ V : Submodule ℂ (n × X.Φ → ℂ), Module.finrank ℂ V = d ∧
  ∀ v ∈ V, v ≠ 0 → (ArtinSoluble.Z.K.herm W.H v v).re < 0}

def U : Subgroup (GL n k) where
  carrier := {g | ∀ x y, W.h (g.1 *ᵥ x) (g.1 *ᵥ y) = W.h x y}
  one_mem' := by simp
  mul_mem' {a b} ha hb x y := by simp only [Units.val_mul, ← mulVec_mulVec]; rw [ha, hb]
  inv_mem' {a} ha x y := by
    have := ha (a⁻¹.1 *ᵥ x) (a⁻¹.1 *ᵥ y)
    simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at this
    exact this.symm

def IsEven (Λ : Submodule (𝓞 k) (n → k)) : Prop := ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ m : ℤ, W.pair x y = 2 * m

def IsSec (s : List (TChart n X)) (f : (n × X.Φ → ℂ) → ℂ) : Prop :=
  (∀ i ∈ s, IsChart i) ∧ ∃ (Λ : Submodule (𝓞 k) (n → k)) (m : ℕ) (g : (n × X.Φ → ℂ) → ℂ),
    IsLattice n Λ ∧ W.IsEven Λ ∧ (∀ i ∈ s, Λ ≤ i.Λ) ∧
    IsInt X.ι (cLat n X Λ) (W.H + m • (s.map TChart.H₀).sum) g ∧
    ∀ z ∈ gen s, f z = g z / (s.map fun i => i.θ z).prod ^ m

def IsCoch (d : ℕ) (f : Coch n X) : Prop :=
  (∀ s, s.length = d + 1 → (∀ i ∈ s, IsChart i) → W.IsSec s (f s)) ∧
  ∀ s z, (s.length ≠ d + 1 ∨ z ∉ gen s ∨ ¬ ∀ i ∈ s, IsChart i) → f s z = 0

def IsCocycle (d : ℕ) (f : Coch n X) : Prop := W.IsCoch d f ∧ dC f = 0

def Z (d : ℕ) : Submodule (complexPadicIntegers X.ι) (Coch n X) := Submodule.span _ {f | W.IsCocycle d f}

def B (d : ℕ) : Submodule (complexPadicIntegers X.ι) (Coch n X) :=
  Submodule.span _ {g | ∃ f, (d = 0 → f = 0) ∧ W.IsCoch (d - 1) f ∧ g = dC f}

def dual (Λ : Submodule (𝓞 k) (n → k)) : AddSubgroup (n → k) where
  carrier := {x | ∀ y ∈ Λ, ∃ m : ℤ, W.pair x y = m}
  zero_mem' y _ := ⟨0, by simp [pair, h]⟩
  add_mem' {a b} ha hb y hy := by
    obtain ⟨m, hm⟩ := ha y hy; obtain ⟨m', hm'⟩ := hb y hy
    exact ⟨m + m', by simp only [pair, h, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, map_add] at *; push_cast; rw [← hm, ← hm']⟩
  neg_mem' {a} ha y hy := by
    obtain ⟨m, hm⟩ := ha y hy
    exact ⟨-m, by simp only [pair, h, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, map_neg] at *; push_cast; rw [← hm]⟩

def IsSecAt (Λ : Submodule (𝓞 k) (n → k)) (s : List (TChart n X)) (f : (n × X.Φ → ℂ) → ℂ) : Prop :=
  (∀ i ∈ s, IsChart i ∧ Λ ≤ i.Λ) ∧ ∃ (m : ℕ) (g : (n × X.Φ → ℂ) → ℂ),
    IsInt X.ι (cLat n X Λ) (W.H + m • (s.map TChart.H₀).sum) g ∧
    ∀ z ∈ gen s, f z = g z / (s.map fun i => i.θ z).prod ^ m

def IsCochAt (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ) (f : Coch n X) : Prop :=
  (∀ s, s.length = d + 1 → (∀ i ∈ s, Λ ≤ i.Λ ∧ IsChart i) → W.IsSecAt Λ s (f s)) ∧
  ∀ s z, (s.length ≠ d + 1 ∨ z ∉ gen s ∨ ¬ ∀ i ∈ s, Λ ≤ i.Λ ∧ IsChart i) → f s z = 0

def coboundaryAtLattice (Λ : Submodule (𝓞 k) (n → k)) (f : Coch n X) : Coch n X :=
  fun s z => if ∀ i ∈ s, Λ ≤ i.Λ ∧ IsChart i then dC f s z else 0

def ZAt (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ) : Submodule (complexPadicIntegers X.ι) (Coch n X) :=
  Submodule.span _ {f | W.IsCochAt Λ d f ∧ coboundaryAtLattice Λ f = 0}
def BAt (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ) : Submodule (complexPadicIntegers X.ι) (Coch n X) :=
  Submodule.span _ {g | ∃ f, (d = 0 → f = 0) ∧ W.IsCochAt Λ (d - 1) f ∧ g = coboundaryAtLattice Λ f}

abbrev HAt (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ) : Type := W.ZAt Λ d ⧸ (W.BAt Λ d).comap (W.ZAt Λ d).subtype

abbrev ω : Type := W.Z W.index ⧸ (W.B W.index).comap (W.Z W.index).subtype

def rho (x : n → k) : ((n × X.Φ → ℂ) → ℂ) →ₗ[ℂ] (n × X.Φ → ℂ) → ℂ := shift W.H (-(emb X.Φ x))

def transChart (x : n → k) (i : TChart n X) : TChart n X where
  Λ := i.Λ.map ((((sInf {N : ℕ | 0 < N ∧ ∀ l ∈ i.Λ, ∃ m : ℤ,
    (N : ℝ) * (ArtinSoluble.Z.K.herm i.H₀ (emb X.Φ l) (emb X.Φ x)).im = m} : ℕ) : 𝓞 k)) • LinearMap.id)
  H₀ := i.H₀
  θ := shift i.H₀ (emb X.Φ x) i.θ

def rhoOnCochains (x : n → k) : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X :=
  LinearMap.pi fun s => ((W.rho x).restrictScalars (complexPadicIntegers X.ι)).comp (LinearMap.proj (s.map (transChart x)))

def gInf (g : W.U) : GL (n × X.Φ) ℂ := X.gl g.1

def moveChart (g : W.U) (i : TChart n X) : TChart n X where
  Λ := i.Λ.map ((Matrix.toLin' g.1.1).restrictScalars (𝓞 k))
  H₀ := ((W.gInf g⁻¹).1)ᵀ * i.H₀ * (W.gInf g⁻¹).1.map star
  θ z := i.θ ((W.gInf g⁻¹).1 *ᵥ z)

def geometricActionOnCochains (g : W.U) : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X :=
  LinearMap.pi fun s => (LinearMap.funLeft (complexPadicIntegers X.ι) ℂ fun z => (W.gInf g⁻¹).1 *ᵥ z).comp
    (LinearMap.proj (s.map (W.moveChart g⁻¹)))

def onω (T : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X) : W.ω →ₗ[complexPadicIntegers X.ι] W.ω :=
  if h : (∀ f ∈ W.Z W.index, T f ∈ W.Z W.index) ∧ (∀ f ∈ W.Z W.index, f ∈ W.B W.index → T f ∈ W.B W.index) then
    Submodule.mapQ _ _ (T.restrict h.1) (fun f hf => h.2 f f.2 hf)
  else 0

def rhoω (x : n → k) : W.ω →ₗ[complexPadicIntegers X.ι] W.ω := W.onω (W.rhoOnCochains x)
def geoω (g : W.U) : W.ω →ₗ[complexPadicIntegers X.ι] W.ω := W.onω (W.geometricActionOnCochains g)
def FixedBy (Λ : Submodule (𝓞 k) (n → k)) (φ : W.ω) : Prop := ∀ x ∈ Λ, W.rhoω x φ = φ

def theta (i₀ : TChart n X) (c : Coch n X) (γ : Fin (W.index + 1) → W.U) : ℂ :=
  c (List.ofFn fun t => W.moveChart (γ t) i₀) 0

end Herm
end ArtinGalois.T
