import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

structure Cover (ι : Type) [Fintype ι] where
  X : Type
  [group : AddCommGroup X]
  [module : Module K X]
  D : Disc p ι X
  rad_zero : D.rad 0 = 0
  add_mor : (D.prod D).IsMor D (CompletedUnramifiedIntegers p K) fun x => x.1 + x.2
  smul_mor : ∀ a : K, D.IsMor D (CompletedUnramifiedIntegers p K) (a • ·)
  frob : ∃ (a : K) (N : ℕ), 0 < N ∧ ∀ x i b, D.T (a • x) i b = D.T x i b ^ p ^ N
  contract : ∀ a : K, ‖a‖ < 1 → ∃ n : ℕ, ∀ x, D.rad (a ^ n • x) ≤ D.rad x ^ 2
  q : Emb p K → X → ℂ_[p]
  q_mem : ∀ τ, q τ ∈ D.holIn (CompletedUnramifiedField p K)
  q_add : ∀ τ x y, q τ (x + y) = q τ x + q τ y
  q_smul : ∀ τ (a : K) x, q τ (a • x) = τ a * q τ x

attribute [instance] Cover.group Cover.module

variable {p K} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

namespace Cover
variable (G : Cover p K ι)

def size (x : G.X) : ℝ := (-Real.log (G.D.rad x))⁻¹ ^ (Fintype.card ι / Module.finrank ℚ_[p] K : ℝ)

structure IsBase (I : ι → Emb p K) (v : G.X) : Prop where
  inj : Function.Injective I
  zeros : G.D.IsZeros (fun i => G.q (I i)) fun a : K => a • v
  ne : ∀ τ ∉ Set.range I, G.q τ v ≠ 0

def IsStd {j : ℕ} (G : Cover p K (Fin j)) (U : Unif p K) : Prop := ∀ τ x,
  HasSum (fun i : ℤ => ∑ c : Fin j, τ U.π ^ ((c : ℕ) - i * j) * G.D.T x c (ppow p (U.d τ + U.f * i))) (G.q τ x)

structure Iso (G' : Cover p K ι) extends G.X ≃ₗ[K] G'.X where
  mor : G.D.IsMor G'.D (CompletedUnramifiedIntegers p K) toLinearEquiv
  mor_symm : G'.D.IsMor G.D (CompletedUnramifiedIntegers p K) toLinearEquiv.symm
  q_eq : ∀ τ, ∃ c ∈ CompletedUnramifiedField p K, c ≠ 0 ∧ ∀ x, G'.q τ (toLinearEquiv x) = c * G.q τ x

structure IsInd (f : ℕ) (r : Emb p K → ℕ) (b : ι → K) : Prop where
  two_le : 2 ≤ f
  roots : ∃ t : K, IsPrimitiveRoot t (p ^ f - 1) ∧ (∀ σ τ : Emb p K, σ t ^ p ^ r τ = τ t ^ p ^ r σ) ∧
    ∃ B : Module.Basis (Fin f × ι) ℚ_[p] K, ∀ i, B i = t ^ (i.1 : ℕ) * b i.2
  q_eq : ∀ τ x, HasSum (fun l : ℤ => ∑ i, τ (b i) * (p : ℂ_[p]) ^ (-l) * G.D.T x i (ppow p (r τ + f * l))) (G.q τ x)

structure IsMult (w : AddChar G.X ℂ_[p]) (c : Emb p K → ℂ_[p]) : Prop where
  mem : ⇑w ∈ G.D.holIn (CompletedUnramifiedIntegers p K)
  cont : ∀ x, Continuous fun a : K => w (a • x)
  bij : ∀ ψ : AddChar K ℂ_[p], Continuous ψ → ∃! x, ∀ a, w (a • x) = ψ a
  c_mem : ∀ τ, c τ ∈ CompletedUnramifiedField p K
  c_ne : ∀ τ, c τ ≠ 0
  log : ∀ x, P.padicLogarithm (w x) = ∑ τ, c τ * G.q τ x
  coord : ∃ b : Module.Basis ι ℚ_[p] K, ∀ x i (n : ℕ),
    Tendsto (fun N : ℕ => (w ((b i / p ^ (n + N)) • x) - 1) ^ p ^ N) atTop (𝓝 (G.D.T x i (ppow p (-n))))

variable [DecidableEq ι]

def act (a : K) : M p ι →L[ℂ_[p]] M p ι := G.D.pull G.D (a • ·)

def cob (U : Unif p K) (c : ℂ_[p]) : Submodule ℂ_[p] (M p ι) := LinearMap.range (c • (G.act U.π).toLinearMap - 1)

def frac (I : ι → Emb p K) (v : G.X) (Ψ : K → ℂ_[p]) (k : Emb p K → ℤ) : M p ι :=
  G.D.frac (fun i => G.q (I i) ^ (k (I i)).toNat) (fun a : K => a • v) Ψ (∏ τ, G.q τ ^ (-k τ).toNat)
    (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ ^ (k τ).toNat)

structure FractionHypotheses (I : ι → Emb p K) (v : G.X) (Ψ : K → ℂ_[p]) (k : Emb p K → ℤ) : Prop where
  base : G.IsBase I v
  schwartz : IsSchwartz Ψ
  pos : ∀ i, 1 ≤ k (I i)
  origin : Ψ 0 = 0 ∨ ∀ τ ∉ Set.range I, k τ ≤ 0

end Cover

structure Mul (G₁ : Cover p K ι) (G₂ : Cover p K κ) (G : Cover p K ν) where
  map : G₁.X →ₗ[K] G₂.X →ₗ[K] G.X
  mor : (G₁.D.prod G₂.D).IsMor G.D (CompletedUnramifiedIntegers p K) fun x => map x.1 x.2
  q_map : ∀ τ x y, G.q τ (map x y) = G₁.q τ x * G₂.q τ y
  size_map : ∃ B > 0, ∀ x y, G₁.size x * G₂.size y ≤ B * G.size (map x y) ∧ G.size (map x y) ≤ B * (G₁.size x * G₂.size y)

structure Tower (U : Unif p K) (N : ℕ) where
  rank : Module.finrank ℚ_[p] K = N + 1
  G : ∀ j ≤ N, Cover p K (Fin (j + 1))
  pos : 0 < N
  isStd : ∀ j (h : j < N), (G j h.le).IsStd U
  w : AddChar (G N le_rfl).X ℂ_[p]
  c : Emb p K → ℂ_[p]
  isMult : (G N le_rfl).IsMult w c
  mul : ∀ j (h : j < N), Mul (G 0 N.zero_le) (G j h.le) (G (j + 1) h)
  prod : ∀ j (h : j ≤ N), (Fin (j + 1) → (G 0 N.zero_le).X) → (G j h).X
  prod_zero : ∀ x, prod 0 N.zero_le x = x 0
  prod_succ : ∀ j (h : j < N) x i, prod (j + 1) h x = (mul j h).map (x i) (prod j h.le (x ∘ i.succAbove))

end ArtinSoluble.C.Rec
