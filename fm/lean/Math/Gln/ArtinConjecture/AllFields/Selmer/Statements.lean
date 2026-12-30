import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.AllFields.Selmer.AuxiliaryPrime
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.AllFields.Selmer.Obstruction.Main
import Gln.ArtinConjecture.AllFields.Selmer.RamifiedPrimes

namespace ArtinAllFields.AppS
open ArtinSoluble Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S Z : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {w : Place p} {τ φ : K.toSubgroup}

section Finite
open DiscreteCohomology Dual

theorem inv_deep (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) : ∃ u : ℤ_[p]ˣ, ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (α : Representation R K.toSubgroup M), IsTwist α → ∀ c ∈ Z2 α w.D, Dual.inv w c = pmul (u : ℤ_[p]) (c τ φ - c φ τ) :=
  RamifiedPrimes₂.exists_unit hq

theorem smul_obstruction {R R' M M' A : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup A] {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ A}
    (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B) (hu : ∀ w ∉ S, TrivialOn ρ w.I)
    (L : σ → Submodule R (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D) (k : ℕ)
    (hk : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B x y = 0) → k • y ∈ B1 ρ' ⊤)
    {c : K.toSubgroup → K.toSubgroup → M} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k • c a b = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, k • t i - u ∈ L i :=
  SelmerObstruction.smul_obstruction hK hS hv hB hu L hL k hk hc hl t hs ht

end Finite

variable {A κ ι : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι κ}

theorem selmerCocyclesTrivialOn_add (hS : IsLevel K S) (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (he : (1 - ρ φ).det ≠ 0) :
    ρ.selmerCocyclesTrivialOn A (S ∪ w.prime K) Z = ρ.selmerCocyclesTrivialOn A S Z ∧
      ρ.selmerCocyclesTrivialOn A (S ∪ w.prime K) (Z ∪ w.prime K) = ρ.selmerCocyclesTrivialOn A S Z := Points.selmerCocyclesTrivialOn_add hρ hw hq he

theorem unram_of_orth (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hρ : ρ.IsRep A S) (hw : w ∉ S)
    (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hu : w.I ≤ K) {ℓ : ι → κ} (hℓ : IsLineMat 1 (ρ φ) ℓ 0 0) {h y : K.toSubgroup → ι → κ}
    (hh : h ∈ ρ.cocycles A S) (hf : ℓ ⬝ᵥ h φ ≠ 0) (hy : y ∈ (ρ.tate A).cocycles A (S ∪ w.prime K))
    (ho : ∑ i, Tate.pair A (Tate.loc (v i) h) (Tate.loc (v i) y) = 0) : y ∈ (ρ.tate A).cocycles A S :=
  Points.unram_of_orth hK hS hv hρ hw hq hu hℓ hh hf hy ho

end ArtinAllFields.AppS
