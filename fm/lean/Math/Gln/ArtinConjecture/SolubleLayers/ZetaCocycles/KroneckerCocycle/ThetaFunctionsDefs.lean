import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
noncomputable section
open Matrix NumberField
open scoped ComplexOrder Real
namespace ArtinSoluble.Z.K
variable {J : Type} [Fintype J]

structure IsLat (L : Submodule ℤ (J → ℂ)) : Prop where
  discrete : DiscreteTopology L
  span : Submodule.span ℝ (L : Set (J → ℂ)) = ⊤

def tors (L : Submodule ℤ (J → ℂ)) : Set (J → ℂ) := {x | ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ L}

structure IsPol (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) : Prop where
  lat : IsLat L
  pos : H.PosDef
  even : ∀ a ∈ L, ∀ b ∈ L, ∃ m : ℤ, (herm H a b).im = 2 * m

def shift (H : Matrix J J ℂ) (a : J → ℂ) : ((J → ℂ) → ℂ) →ₗ[ℂ] (J → ℂ) → ℂ where
  toFun θ z := Complex.exp (-(π * herm H z a + π * herm H a a / 2)) * θ (z + a)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def theta (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) : Submodule ℂ ((J → ℂ) → ℂ) where
  carrier := {θ | (∀ z, AnalyticAt ℂ θ z) ∧ ∀ a ∈ L, shift H a θ = θ}
  zero_mem' := ⟨fun _ => analyticAt_const, fun _ _ => map_zero _⟩
  add_mem' h h' := ⟨fun z => (h.1 z).add (h'.1 z), fun a ha => by rw [map_add, h.2 a ha, h'.2 a ha]⟩
  smul_mem' c _ h := ⟨fun z => analyticAt_const.mul (h.1 z), fun a ha => by rw [map_smul, h.2 a ha]⟩

def normalisedValue (H : Matrix J J ℂ) (θ : (J → ℂ) → ℂ) (x : J → ℂ) : ℂ := Complex.exp (-(π * herm H x x / 2)) * θ x

def IsAff (L : Submodule ℤ (J → ℂ)) (U : Set (J → ℂ)) : Prop :=
  ∃ H, IsPol L H ∧ ∃ θ ∈ theta L H, U = {z | θ z ≠ 0}

def IsReg (L : Submodule ℤ (J → ℂ)) (U : Set (J → ℂ)) (G : (J → ℂ) → ℂ) : Prop :=
  ∃ H, IsPol L H ∧ ∃ θ₀ ∈ theta L H, ∃ θ₁ ∈ theta L H, ∀ z ∈ U, θ₀ z ≠ 0 ∧ G z = θ₁ z / θ₀ z

def regRing (L : Submodule ℤ (J → ℂ)) (U : Set (J → ℂ)) : Subalgebra ℂ (U → ℂ) :=
  Algebra.adjoin ℂ ((fun G z => G z.1) '' {G | IsReg L U G})

def IsZeta (L : Submodule ℤ (J → ℂ)) (U : Set (J → ℂ)) (G : (J → ℂ) → ℂ) : Prop :=
  ∃ H, IsPol L H ∧ ∃ θ ∈ theta L H, ∃ v, ∀ z ∈ U, θ z ≠ 0 ∧ G z = fderiv ℂ θ z v / θ z

def natAlg (M U : Set (J → ℂ)) : Subalgebra ℂ ((J → ℂ) → ℂ) :=
  Algebra.adjoin ℂ {G | ∃ L, tors L = M ∧ (IsReg L U G ∨ IsZeta L U G)}

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

structure IsInt (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) (θ : (J → ℂ) → ℂ) : Prop where
  mem : θ ∈ theta L H
  le : ∀ x ∈ tors L, ‖ι (normalisedValue H θ x)‖ ≤ 1

structure Chart (L : Submodule ℤ (J → ℂ)) where
  H : Matrix J J ℂ
  θ : (J → ℂ) → ℂ
  pol : IsPol L H
  int : IsInt ι L H θ

def complexPadicIntegers : Subring ℂ where
  carrier := {z | ‖ι z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  mul_mem' {a b} (ha : _ ≤ _) (hb : _ ≤ _) := by simpa using mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' {a b} ha hb := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

namespace Chart
variable {ι} {L : Submodule ℤ (J → ℂ)} (c : Chart ι L)

def gen : Set (J → ℂ) := {z | c.θ z ≠ 0}

def tube : Set (J → ℂ) := {x | x ∈ tors L ∧ ‖ι (normalisedValue c.H c.θ x)‖ = 1}

def IsFn (G : (J → ℂ) → ℂ) : Prop :=
  ∃ (m : ℕ) (θ₁ : _), IsInt ι L (m • c.H) θ₁ ∧ ∀ z ∈ c.gen, G z = θ₁ z / c.θ z ^ m

def ring : Subalgebra (complexPadicIntegers ι) (c.gen → ℂ) := Algebra.adjoin _ ((fun G z => G z.1) '' {G | c.IsFn G})

end Chart

variable {k : Type} [Field k] [NumberField k] (Φ : Finset (k →+* ℂ))

def emb {n : Type} : (n → k) →+ (n × Φ → ℂ) where
  toFun x a := a.2.1 (x a.1)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def stdLat (n : Type) : Submodule ℤ (n × Φ → ℂ) :=
  ((emb Φ).comp ((algebraMap (𝓞 k) k).toAddMonoidHom.compLeft n)).range.toIntSubmodule

def IsPeriod (Ω : Φ → ℂ_[p]) : Prop :=
  ∃ C : ℝ, ∀ (r : ℕ) (c : Chart ι (stdLat Φ Unit)) G, c.IsFn G →
    (∀ y : k, IsIntegral ℤ ((p : k) ^ r * y) → emb Φ (fun _ => y) ∈ c.tube ∧
      G (emb Φ fun _ => y) = Complex.exp (2 * π * Complex.I * (Algebra.trace ℚ k y : ℚ))) →
    ∀ v : Φ → ℂ, (∀ σ, ‖ι (v σ)‖ ≤ 1) → ‖ι (fderiv ℂ G 0 fun a => v a.2) - ∑ σ, Ω σ * ι (v σ)‖ ≤ C * (p : ℝ)⁻¹ ^ r

def period : Φ → ℂ_[p] := Classical.epsilon (IsPeriod ι Φ)

end ArtinSoluble.Z.K
