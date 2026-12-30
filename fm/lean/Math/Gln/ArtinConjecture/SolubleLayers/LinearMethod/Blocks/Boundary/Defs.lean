import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

section
variable {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Fintype n] [DecidableEq n]

def Same (Φ : weil K) (s : ℝ) {ρ ρ' : ContinuousWeilRep K R n} (x : Coh ρ) (x' : Coh ρ') : Prop :=
  ∃ c ∈ Z1 ρ, ∃ c' ∈ Z1 ρ', cls ρ c = x ∧ cls ρ' c' = x' ∧
    ∀ j ∈ Set.Ico 0 (deg Φ.1), inertiaRestrict₂ (about (s + j)) (c - c') ∈ LinearMap.range (inertiaCoboundary₃ _ ρ)
end

variable (K) in
structure Fam where
  {R : Type}
  [ring : NormedCommRing R]
  [alg : Algebra (Unr p) R]
  [coef : Coef p R]
  δ : Kˣ →ₜ* Rˣ

attribute [instance] Fam.ring Fam.alg Fam.coef

instance (A : Fam K) : IsUltrametricDist A.R := A.coef.ultra
instance (A : Fam K) : CompleteSpace A.R := A.coef.complete

def Fam.t (A : Fam K) (u : Kˣ) : A.R := A.δ u - 1

def Ker (d : Kˣ) : Prop := ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1

def size (u : Kˣ) : ℝ := ‖Algebra.norm ℚ_[p] (u : K) - 1‖

structure Good (g : Kˣ) (c : ℕ) (A : Fam K) : Prop where
  pos : 0 < ‖A.t g‖
  scale : IsScale (A.t g)
  unit : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(A.δ u : A.R)‖ ≤ 1
  prime : ‖(p : A.R)‖ ≤ ‖A.t g‖ ^ c
  ker : ∀ d, Ker d → ‖A.t d‖ ≤ ‖A.t g‖ ^ c

def Fam.centre (A : Fam K) (g : Kˣ) : ℝ := Blk.centre p (size g) ‖A.t g‖

structure Iso (A B : Fam K) where
  f : A.R →+* B.R
  g : B.R →+* A.R
  spec : Spec f A.δ B.δ
  inv : Spec g B.δ A.δ
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x

variable {A B : Fam K}

theorem Iso.map_t (h : Iso A B) (u) : h.f (A.t u) = B.t u := by simp [Fam.t, h.spec.eq]

theorem Good.mono {g c c'} (h : Good g c' A) (le : c ≤ c') : Good g c A :=
  have := pow_le_pow_of_le_one h.pos.le h.scale.lt.le le
  { h with prime := h.prime.trans this, ker := fun d k => (h.ker d k).trans this }

end ArtinSoluble.L.Blk.BlockBoundary
