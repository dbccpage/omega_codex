import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.TestVector
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
open ArtinSoluble.P ArtinSoluble.P.Phase
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C) (f : ℕ)

structure FlipDat where
  seven : 7 ≤ p
  ordinary : X.mixed = ∅
  c : ℂ_[p] →+* C
  norm_c : ∀ x, ‖c x‖ = ‖x‖
  c_coe : ∀ x : PadicAlgCl p, c x = algebraMap _ C x
  τ : Bool → ℕ → k →+* ℂ
  mem : ∀ r, τ true r ∈ X.Φ
  conj : ∀ r, τ false r = ComplexEmbedding.conjugate (τ true r)
  succ : ∀ u r x, c (X.ι (τ u (r + 1) x)) = B.ς (c (X.ι (τ u r x)))
  eq_iff : ∀ r r', τ true r = τ true r' ↔ r ≡ r' [MOD f]

variable (k p C) in
structure FlipCst where
  b : ℕ → (Af k)ˣ
  h : Bool → ℕ → C
  u : ℕ → C
  norm_h : ∀ u r, ‖h u r‖ = (p : ℝ)⁻¹ ^ (1 / (p - 1 : ℝ) - 1 / (p ^ f - 1 : ℝ))
  norm_u : ∀ r, ‖u r‖ = 1

namespace FlipDat
variable {X B f} (T : FlipDat X B f) {κ : Type} [Field κ] [Fintype κ] [CharP κ p] (L : Cover B f κ)
  (cs : FlipCst k p C f) [DecidableEq n]

def cm (r : ℕ) : CMTypeData k p := X.flip (T.τ true r) (cs.b r)

def IsDen (s : ℕ) (x : n → Af k) : Prop := ∀ i u, ‖(p : ℂ_[p]) ^ s * padicEmb X.ι (T.τ u 0) (x i)‖ ≤ 1

open Classical in
def locFn (r s : ℕ) (x : n → Af k) (m : ℕ) (e : n → (k →+* ℂ) → ℕ) (y : n × Bool → WittVector p κ) : C :=
  ∏ a, if ‖B.type L.τ₀ 0 (y a) / p ^ s - T.c (padicEmb X.ι (T.τ a.2 0) (x a.1))‖ ≤ ‖(m : C)‖ then
    ∏ i : Fin (f - 1), (B.type L.τ₀ (r + 1 + i) (y a) / p ^ s) ^ e a.1 (T.τ a.2 (r + 1 + i)) else 0

def value (μ : (n × Bool → IntAwayPrime p) → ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (r s : ℕ) (x : n → Af k) (m : ℕ)
    (e : n → (k →+* ℂ) → ℕ) : C :=
  cs.u r ^ Fintype.card n *
    (∏ a : n × Bool, ((e a.1 (T.τ a.2 r)).factorial : C) * (p ^ s / cs.h a.2 r) ^ (e a.1 (T.τ a.2 r) + 1)) *
    ∑' α : Idx p (n × Bool), L.tv r (T.locFn L r s x m e) (Finsupp.equivFunOnFinite.symm fun a => e a.1 (T.τ a.2 r)) α *
      T.c (μ (p ^ (f * s) • α.1) ((T.cm cs r).test x m e))

end FlipDat
end ArtinSoluble.Z.K
