import Mathlib
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGalois.HadamardMahlerCover
variable (K : Type) [Field K] [NumberField K] (N : ℕ)
def PosDefHermitianPoints : Set (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) := {h | ∀ w, (h w).PosDef}
def X1 : Set (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) := {h | h ∈ PosDefHermitianPoints K N ∧ ∏ w, (h w).det = 1}
variable {K N}
def at' (w : InfinitePlace K) (g : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) ℂ := g.map w.embedding
def act (g : Matrix (Fin N) (Fin N) K) (h : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) :
    InfinitePlace K → Matrix (Fin N) (Fin N) ℂ := fun w => at' w g * h w * (at' w g)ᴴ
def len (h : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) (x : Fin N → K) : ℝ :=
  ∑ w, (star (fun i => w.embedding (x i)) ⬝ᵥ ((h w)⁻¹ *ᵥ fun i => w.embedding (x i))).re
def Int (x : Fin N → K) : Prop := ∀ i, IsIntegral ℤ (x i)
def IsIntegralGL (g : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ a b, IsIntegral ℤ (g a b)) ∧ IsUnit g.det ∧ ∀ a b, IsIntegral ℤ ((g⁻¹) a b)
def HadamardShortColumnsDependent : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (N : ℕ), 0 < N →
  ∃ c : ℝ, 0 < c ∧ ∀ h ∈ X1 K N, ∀ x : Fin N → Fin N → K, (∀ i, Int (x i) ∧ len h (x i) < c) →
    (Matrix.of fun a i => x i a).det = 0
def MahlerX : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (N : ℕ) (c : ℝ), 0 < c →
  ∃ C : Set (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ), IsCompact C ∧ C ⊆ X1 K N ∧
    ∀ h ∈ X1 K N, (∀ x : Fin N → K, Int x → x ≠ 0 → c ≤ len h x) → ∃ g, IsIntegralGL g ∧ act g h ∈ C
end ArtinGalois.HadamardMahlerCover
