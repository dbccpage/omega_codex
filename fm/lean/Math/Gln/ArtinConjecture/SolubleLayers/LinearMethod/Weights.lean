import Mathlib
open Filter Topology
noncomputable section
namespace ArtinSoluble.L

@[ext] structure Basic where
  b : ℕ
  κ : ℕ

namespace Basic
variable (W : Basic)

def one : Basic := ⟨0, 1⟩
def N : ℕ := 2 * W.b + 1
def top : ℕ := W.b * W.κ
def wt (j : Fin W.N) : ℤ := (j : ℕ) * W.κ - W.top
def weights : Finset ℤ := Finset.univ.image W.wt
def fac (w : ℤ) : ℕ := ∏ j, (W.wt j + w - 1).toNat.factorial
def poly {A : Type} [CommRing A] (w : A) : A := ∏ j, ∏ i ∈ Finset.Ico (W.wt j) W.top, (w + i)
def size (w : ℤ) : ℤ := W.N * (2 * w - 1)

end Basic

variable (p : ℕ) [Fact p.Prime]

abbrev Emb (K : Type) [Field K] [Algebra ℚ_[p] K] : Type := K →ₐ[ℚ_[p]] PadicAlgCl p

abbrev PField : Type := IntermediateField ℚ_[p] (PadicAlgCl p)

variable {p}

class HasQuad (K : PField p) : Prop where
  mem : ∀ x : PadicAlgCl p, x ^ p ^ 2 = x → x ∈ K

open Classical in
def side {K : PField p} (σ : Emb p K) : Bool := ∀ x : K, x ^ p ^ 2 = x → σ x = x

def cmType (K : PField p) [FiniteDimensional ℚ_[p] K] (t : Bool) : Finset (Emb p K) := {σ | side σ = t}

variable {K A : Type} [NormedField K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [CommRing A] [TopologicalSpace A] [Algebra (PadicAlgCl p) A]

def HasWeights (δ : Kˣ → Aˣ) (w : Emb p K → A) : Prop :=
  ∀ (x : K) (u : ℕ → Kˣ), (∀ᶠ n in atTop, (u n : K) = 1 + (p : K) ^ n * x) →
    Tendsto (fun n => ((p : PadicAlgCl p) ^ n)⁻¹ • ((δ (u n) : A) - 1)) atTop (𝓝 (∑ σ : Emb p K, σ x • w σ))

def wt (δ : Kˣ → Aˣ) : Emb p K → A := Classical.epsilon (HasWeights δ)

def Basic.PosOn (W : Basic) (s : Finset (Emb p K)) (δ : Kˣ → Aˣ) (w : Emb p K → ℤ) : Prop :=
  ∀ σ ∈ s, L.wt δ σ = w σ ∧ W.top < w σ

variable (p) in
def Basic.P (W : Basic) (δ : Kˣ → Aˣ) : A := ∏ σ : Emb p K, W.poly (L.wt δ σ)

end ArtinSoluble.L
