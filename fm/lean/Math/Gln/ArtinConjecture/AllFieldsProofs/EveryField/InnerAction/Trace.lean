import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Lattice
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.TraceCriterion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

def comb {O : Type*} {K L : Type} [Semiring K] [Semiring L] {d : ℕ} (ψ : K →+* L) (ρ : O → Matrix (Fin d) (Fin d) K) (w : O →₀ L) :
    Matrix (Fin d) (Fin d) L :=
  w.sum fun T c => c • (ρ T).map ψ

def spanMap {O : Type*} {K L : Type} [Field K] [Field L] (ψ : K →+* L) (I : Submodule K (O →₀ K)) : Submodule L (O →₀ L) :=
  Submodule.span L ((Finsupp.mapRange ψ ψ.map_zero) '' (I : Set (O →₀ K)))

theorem exists_inner_alg {K0 : Type} {O : Type*} [Field K0] [CharZero K0] [Ring O] {s : ℕ} (d : Fin s → ℕ)
    (ρ : ∀ k, O → Matrix (Fin (d k)) (Fin (d k)) K0)
    (add : ∀ k T T', ρ k (T + T') = ρ k T + ρ k T') (mul : ∀ k T T', ρ k (T * T') = ρ k T * ρ k T')
    (I : Submodule K0 (O →₀ K0)) (hl : ∀ w ∈ I, ∀ T : O, w.mapDomain (T * ·) ∈ I) (hr : ∀ w ∈ I, ∀ T : O, w.mapDomain (· * T) ∈ I)
    (D : Subring K0) [IsNoetherianRing D] (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a)
    (c0 : K0) (hc0 : c0 ∈ D) (ne0 : c0 ≠ 0) (den : ∀ k T i j, c0 * ρ k T i j ∈ D) :
    ∃ (h : ℕ) (m : O →+* Matrix (Fin h) (Fin h) K0),
      (∀ (T T' : O) (c : K0), (∀ k, ρ k T' = c • ρ k T) → m T' = c • m T) ∧
      (∃ c ∈ D, c ≠ 0 ∧ ∀ T i j, c * m T i j ∈ D) ∧
      ∀ (L : Type) [Field L] (ψ : K0 →+* L) (w : O →₀ L),
        (∀ u ∈ spanMap ψ I, ∀ k, IsNilpotent (comb ψ (ρ k) w * comb ψ (ρ k) u)) ↔ comb ψ m w = 0 :=
  exists_inner_alg_aux d ρ add mul I hl hr D frac c0 hc0 ne0 den

end ArtinAllFieldsProofs.ComplexesToMatrices
