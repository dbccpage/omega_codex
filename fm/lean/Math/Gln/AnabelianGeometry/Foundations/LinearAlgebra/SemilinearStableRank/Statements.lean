import Mathlib

namespace PadicSections
namespace G

def twistedMatrixProd {k : Type} [Field k] {w : ℕ} (m : Matrix (Fin w) (Fin w) k) (σ : RingAut k) :
    Matrix (Fin w) (Fin w) k :=
  ((List.range w).map (fun i => m.map (fun x => (σ ^ i) x))).prod

def stablePartSet {V : Type} [AddCommGroup V] (T : V →+ V) : Set V := ⋂ i : ℕ, Set.range (T^[i])

noncomputable def stableRank (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V] (T : V →+ V) : ℕ :=
  Module.finrank k (Submodule.span k (stablePartSet (V := V) T))

def SemilinearStableRank : Prop := ∀ (k : Type) [Field k] (σ : RingAut k)
  (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V),
  (∀ (c : k) (v : V), T (c • v) = σ c • T v) →
  (∃ U : Submodule k V, (U : Set V) = stablePartSet T ∧ T '' (U : Set V) = U ∧
    ∀ U' : Submodule k V, T '' (U' : Set V) = U' → U' ≤ U) ∧
  (∀ (b : Module.Basis (Fin (Module.finrank k V)) k V) (m : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k),
      (∀ j, T (b j) = ∑ i, m i j • b i) → stableRank k T = (twistedMatrixProd m σ).rank) ∧
  (∀ U' : Submodule k V, (∀ v ∈ U', T v ∈ U') →
      (⋂ i : ℕ, T^[i] '' (U' : Set V)) = stablePartSet T ∩ U' ∧
      (⋂ i : ℕ, (Submodule.mkQ U') '' Set.range (T^[i])) = (Submodule.mkQ U') '' stablePartSet T) ∧
  (∀ (V' : Type) [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (τ ρ : RingAut k)
      (A : V →+ V') (B : V' →+ V), (∀ (c : k) v, A (c • v) = τ c • A v) → (∀ (c : k) v, B (c • v) = ρ c • B v) →
      stableRank k (B.comp A) = stableRank k (A.comp B)) ∧
  (∀ (s : ℕ) (ph : V →+ V) (b : Module.Basis (Fin (Module.finrank k V)) k V) (Al : V →ₗ[k] V),
      1 ≤ s → Function.Bijective ph → (∀ (c : k) v, ph (c • v) = (σ⁻¹ ^ s) c • ph v) → (∀ v, T (ph v) = ph (T v)) →
      (∀ v, Al v = T^[s] (ph v)) →
      (LinearMap.toMatrix b b Al).charpolyRev.natDegree = stableRank k T)

def powTwistedMatrixProd {k : Type} [CommRing k] {w : ℕ} (m : Matrix (Fin w) (Fin w) k) (q : ℕ) :
    Matrix (Fin w) (Fin w) k :=
  ((List.range w).map (fun i => m.map (· ^ q ^ i))).prod

def TwistedRankSemicontinuity : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (al w : ℕ)
  (N : Matrix (Fin w) (Fin w) (Polynomial k)) (t0 : k),
  Set.Finite {t : k | (powTwistedMatrixProd (N.map (Polynomial.eval t)) (p ^ al)).rank < (powTwistedMatrixProd (N.map (Polynomial.eval t0)) (p ^ al)).rank} ∧
  ∀ (M De : Matrix (Fin w) (Fin w) k), IsUnit De →
    (powTwistedMatrixProd (De⁻¹ * M * De.map (· ^ p ^ al)) (p ^ al)).rank = (powTwistedMatrixProd M (p ^ al)).rank

end G
end PadicSections
