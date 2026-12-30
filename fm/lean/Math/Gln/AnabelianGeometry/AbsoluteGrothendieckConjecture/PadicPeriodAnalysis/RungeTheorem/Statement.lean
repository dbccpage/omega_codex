import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

universe u v w

variable {K : Type u} [NontriviallyNormedField K]

def discGaussNorm (c : K) (μ : ℝ) (P : K[X]) : ℝ :=
  (P.comp (X + C c)).gaussNorm (NormedField.toAbsoluteValue K) μ

def discUnionAlgebraActs {ι : Type v} (γ : ι → K) (μ : ℝ) {X : Type w} [NormedAddCommGroup X]
    [NormedSpace K X] (na : X →L[K] X) : Prop :=
  ∃ C : ℝ, ∀ (P : K[X]) (M : ℝ), (∀ j, discGaussNorm (γ j) μ P ≤ M) → ‖aeval na P‖ ≤ C * M

def discIdempotentsAct {ι : Type v} [Fintype ι] [DecidableEq ι] (γ : ι → K) (μ : ℝ)
    {X : Type w} [NormedAddCommGroup X] [NormedSpace K X] (na : X →L[K] X) : Prop :=
  ∃ e : ι → (X →L[K] X),
    (∀ i, ∃ Q : ℕ → K[X], Tendsto (fun k => aeval na (Q k)) atTop (𝓝 (e i))) ∧
    (∀ i j, e i * e j = if i = j then e i else 0) ∧
    (∑ i, e i = 1) ∧
    (∀ i, e i * na = na * e i) ∧
    (∀ Y : Submodule K X, IsClosed (Y : Set X) → (∀ y ∈ Y, na y ∈ Y) →
      ∀ i, ∀ y ∈ Y, e i y ∈ Y) ∧
    (∀ i (v : X), v ∈ Set.range (e i) ↔
      ∀ s : ℝ, μ < s → ∃ C : ℝ, ∀ k : ℕ,
        ‖((na - algebraMap K (X →L[K] X) (γ i)) ^ k) v‖ ≤ C * s ^ k) ∧
    (∀ (l : K) (v : X), v ≠ 0 → na v = l • v → ∃ j, ‖l - γ j‖ ≤ μ)

variable (K)

def rungeDiscUnion : Prop :=
  ∀ [IsUltrametricDist K] (ι : Type v) [Fintype ι] [DecidableEq ι] (γ : ι → K) (μ : ℝ),
    0 < μ → (∀ i j, i ≠ j → μ < ‖γ i - γ j‖) →
    (∀ i, ∃ Q : ℕ → K[X], ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ j,
        discGaussNorm (γ j) μ (Q k - if i = j then 1 else 0) ≤ ε) ∧
    (∀ (P : ι → K[X]) (ε : ℝ), 0 < ε → ∃ Q : K[X], ∀ j, discGaussNorm (γ j) μ (Q - P j) ≤ ε) ∧
    (∀ (X : Type w) [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
      (na : X →L[K] X), discUnionAlgebraActs γ μ na → discIdempotentsAct γ μ na)

variable {K}

def diagonalScalarOperator {ι : Type v} [Fintype ι] (γ : ι → K) (X : ι → Type w)
    [∀ o, NormedAddCommGroup (X o)] [∀ o, NormedSpace K (X o)] :
    (∀ o, X o) →L[K] (∀ o, X o) :=
  ContinuousLinearMap.pi fun o => γ o • ContinuousLinearMap.proj o

variable (K)

def discBlockDiagonalization : Prop :=
  ∀ [IsUltrametricDist K] (ι : Type v) [Fintype ι] [DecidableEq ι] (X : ι → Type w)
    [∀ o, NormedAddCommGroup (X o)] [∀ o, NormedSpace K (X o)] [∀ o, IsUltrametricDist (X o)]
    [∀ o, CompleteSpace (X o)] (γ : ι → K) (μ : ℝ) (Ps : (∀ o, X o) →L[K] (∀ o, X o)),
    0 < μ → ‖Ps‖ ≤ μ →
    discUnionAlgebraActs γ μ (diagonalScalarOperator γ X + Ps) ∧
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ Y Z : (∀ o, X o) →L[K] (∀ o, X o),
      ‖Y‖ ≤ q ∧ ‖Z‖ ≤ μ ∧
      (∀ (o o' : ι) (x : X o), μ < ‖γ o - γ o'‖ → Z (Pi.single o x) o' = 0) ∧
      (diagonalScalarOperator γ X + Ps) * (1 + Y) = (1 + Y) * (diagonalScalarOperator γ X + Z)

def taylorProjectorTheorem : Prop :=
  ∀ [IsUltrametricDist K] (p : ℕ), p.Prime → ‖(p : K)‖ = (p : ℝ)⁻¹ →
  ∀ (X : Type w) [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
    (na σ : X →L[K] X) (a : ℝ), na * σ = 1 + σ * na → ‖σ‖ ≤ (p : ℝ) ^ (-a - 2) →
    ∀ v : X, (∀ s : ℝ, (p : ℝ) ^ a < s → ∃ C : ℝ, ∀ k : ℕ, ‖(na ^ k) v‖ ≤ C * s ^ k) →
      let t : ℕ → X := fun k => ((-1 : K) ^ k * ((k.factorial : ℕ) : K)⁻¹) • (σ ^ k) ((na ^ k) v)
      Summable t ∧ na (∑' k, t k) = 0 ∧ (∑' k, t k) - v ∈ Set.range σ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
