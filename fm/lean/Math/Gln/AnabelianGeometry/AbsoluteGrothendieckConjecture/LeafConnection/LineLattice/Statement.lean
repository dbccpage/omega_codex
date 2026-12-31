import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Products

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

section Defs
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ}

def nn_Hol (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (ψ : Fin R → LeafSeriesFractionField 0 CC) : Prop :=
  ∀ i, ∃ g ∈ HolomorphicFunctions β r, ψ i = ik g

def nn_IsLat (L : LeafModule₂ p CC 0 h R f) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ) (a : ℕ)
    (N : Set (Fin R → LeafSeriesFractionField 0 CC)) : Prop :=
  (∀ ψ ∈ N, ∀ φ ∈ N, ψ + φ ∈ N) ∧ (∀ g ∈ HolomorphicFunctions β r, ∀ ψ ∈ N, (ik g : LeafSeriesFractionField 0 CC) • ψ ∈ N) ∧
  (∀ ψ ∈ N, ψ ∈ L.W1 ∧ nn_Hol β r (sK 0 CC ^ a • ψ)) ∧
  ∀ ψ : Fin R → PS 0 CC, (∀ i, ψ i ∈ HolomorphicFunctions β r) → (fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) ∈ L.W1 →
    (sK 0 CC ^ a • fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) ∈ N
end Defs

variable (p : ℕ) [Fact p.Prime]

def LatticeBasisModWZero : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ)
    (L : LeafModule₂ p CC 0 M.h M.R M.f) (r : Fin 1 → ℝ), L = M.lf io β w → M.L1 → M.Tan io β w → Gen β r →
    ∀ (a : ℕ) (N : Set (Fin M.R → LeafSeriesFractionField 0 CC)), nn_IsLat L β r a N →
    ∃ x : Fin M.n → Fin M.R → LeafSeriesFractionField 0 CC, (∀ k, x k ∈ N) ∧
      LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (M.n + 1) → Fin M.R → LeafSeriesFractionField 0 CC) ∧
      ∀ ψ ∈ N, ∃ y : Fin M.n → PS 0 CC, (∀ k, y k ∈ HolomorphicFunctions β r) ∧ ψ - ∑ k, (ik (y k) : LeafSeriesFractionField 0 CC) • x k ∈ L.W0

def StableLatticeExists : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ)
    (L : LeafModule₂ p CC 0 M.h M.R M.f) (r : Fin 1 → ℝ), L = M.lf io β w → M.L1 → M.Tan io β w → Gen β r →
    ∃ (a : ℕ) (N : Set (Fin M.R → LeafSeriesFractionField 0 CC)), nn_IsLat L β r a N ∧ ∀ ψ ∈ N, ∃ φ ∈ N, L.na ψ - φ ∈ L.W0

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
