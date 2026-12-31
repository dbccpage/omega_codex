import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

noncomputable section

section Defs

variable {L : Type*} [NormedField L]

def finiteCombinations {ι : Type*} (S : Subfield L) (e : ι → L) : Set L :=
  {x | ∃ (s : Finset ι) (la : ι → L), (∀ i ∈ s, la i ∈ S) ∧ x = ∑ i ∈ s, la i * e i}

def orthonormalUpToConstant {ι : Type*} (S : Subfield L) (e : ι → L) (c : ℝ) : Prop :=
  (∀ i, ‖e i‖ ≤ 1) ∧
  ∀ (s : Finset ι) (la : ι → L), (∀ i ∈ s, la i ∈ S) →
    ∀ i ∈ s, ‖la i‖ ≤ c * ‖∑ j ∈ s, la j * e j‖

def normsDistinctModValueGroup {n : ℕ} (F : Subfield L) (x : Fin n → L) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ F, ‖x i‖ ≠ ‖a‖ * ‖x j‖

def memSpanPowers (K : Subfield L) (n : ℕ) (vp y : L) : Prop :=
  ∃ a : Fin n → L, (∀ i, a i ∈ K) ∧ y = ∑ i, a i * vp ^ (i : ℕ)

def approximableByFiniteExtension (K P0 C : Subfield L) : Prop :=
  ∀ (r : ℕ) (x : Fin r → L), (∀ k, x k ∈ C) → ∀ δ : ℝ, 0 < δ →
    ∃ (n : ℕ) (vp : L) (y : Fin r → L),
      normsDistinctModValueGroup P0 (fun i : Fin n => vp ^ (i : ℕ)) ∧
      (∀ k, memSpanPowers K n vp (y k)) ∧ (∀ k, ‖x k - y k‖ < δ)

def hasBoundedCoordinates {I : Type*} (C P1 : Subfield L) (b : I → L) (coord : I → L → L) (A : ℝ) : Prop :=
  (∀ i, b i ∈ P1) ∧ (∀ i, ‖b i‖ ≤ A) ∧ (∀ i f, coord i f ∈ C) ∧
  (∀ i f, ‖coord i f‖ ≤ A * ‖f‖) ∧
  (∀ f, HasSum (fun i => coord i f * b i) f) ∧
  (∀ f, Tendsto (fun i => ‖coord i f‖) cofinite (𝓝 0)) ∧
  (∀ f (la : I → L), (∀ i, la i ∈ C) → HasSum (fun i => la i * b i) f → ∀ i, la i = coord i f)

end Defs

def normSumEqMaxOfDistinct (L : Type*) [NormedField L] [IsUltrametricDist L] : Prop :=
  ∀ (F : Subfield L) (n : ℕ) (x : Fin n → L), normsDistinctModValueGroup F x →
    ∀ f : Fin n → L, (∀ i, f i ∈ F) → ‖∑ i, f i * x i‖ = ⨆ i, ‖f i * x i‖

def orthonormalBaseExtension (L : Type*) [NormedField L] [IsUltrametricDist L] : Prop :=
  ∀ (K F : Subfield L), K ≤ F → ∀ (n : ℕ) (vp : L),
    normsDistinctModValueGroup F (fun i : Fin n => vp ^ (i : ℕ)) →
    ∀ (ι : Type) (e : ι → L) (c : ℝ), (∀ o, e o ∈ F) → orthonormalUpToConstant K e c →
    ∀ (s : Finset ι) (la : ι → L), (∀ o ∈ s, memSpanPowers K n vp (la o)) →
      ∀ o ∈ s, ‖la o‖ ≤ c * ‖∑ j ∈ s, la j * e j‖

def completionCoordinates (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] : Prop :=
  ∀ (S : Subfield L), IsClosed (S : Set L) → ∀ (ι : Type) (e : ι → L) (c : ℝ),
    orthonormalUpToConstant S e c → ∀ f ∈ closure (finiteCombinations S e),
      ∃ la : ι → L, (∀ i, la i ∈ S) ∧ (∀ i, ‖la i‖ ≤ c * ‖f‖) ∧
        Tendsto (fun i => ‖la i‖) cofinite (𝓝 0) ∧ HasSum (fun i => la i * e i) f ∧
        ∀ la' : ι → L, (∀ i, la' i ∈ S) → HasSum (fun i => la' i * e i) f → la' = la

def traceDualCoordinateBound (F L : Type*) [NormedField F] [NormedField L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] : Prop :=
  (∀ x : L, ‖Algebra.trace F L x‖ ≤ ‖x‖) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F L) (f : L) (i : ι),
      ‖b.repr f i‖ ≤
        ‖(Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b i‖ * ‖f‖

def completedTensorCoordinates (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] : Prop :=
  ∀ (K P0 P1 C L0 : Subfield L), K ≤ P0 → P0 ≤ P1 → K ≤ C → IsClosed (C : Set L) →
    (∃ x ∈ K, 1 < ‖x‖) →
    ∀ (ι : Type) (e : ι → L) (c : ℝ), (∀ o, e o ∈ P0) → orthonormalUpToConstant K e c →
    approximableByFiniteExtension K P0 C →
    (L0 : Set L) = closure (finiteCombinations C e) →
    ∀ (m : ℕ) (ε : Fin m → L), (∀ k, ε k ∈ P1) →
      (∀ f : L, ∃ a : Fin m → L, (∀ k, a k ∈ L0) ∧ f = ∑ k, a k * ε k) →
      (∀ a : Fin m → L, (∀ k, a k ∈ L0) → ∑ k, a k * ε k = 0 → ∀ k, a k = 0) →
      ∃ (I : Type) (b : I → L) (coord : I → L → L) (A : ℝ), hasBoundedCoordinates C P1 b coord A

def completedTensorInvariants (L : Type*) [NormedField L] : Prop :=
  ∀ (K P1 C : Subfield L) (I : Type) (b : I → L) (coord : I → L → L) (A : ℝ),
    hasBoundedCoordinates C P1 b coord A → K ≤ P1 → K ≤ C →
    ∀ (G : Type) (act : G → L ≃+* L) (χ : G → L),
      (∀ σ x, ‖act σ x‖ = ‖x‖) → (∀ σ, ∀ x ∈ P1, act σ x = x) →
      (∀ σ, ∀ x ∈ C, act σ x ∈ C) → (∀ σ, χ σ ∈ K) →
      (∀ j : ℤ, j ≠ 0 → ∀ x ∈ C, (∀ σ, χ σ ^ j * act σ x = x) → x = 0) →
      (∀ x ∈ C, (∀ σ, act σ x = x) → x ∈ K) →
      ∀ (j : ℤ) (f : L), (∀ σ, χ σ ^ j * act σ f = f) →
        (j ≠ 0 → f = 0) ∧ (j = 0 → f ∈ closure (P1 : Set L))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
