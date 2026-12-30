import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.TwoPoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.Defs

namespace ArtinSoluble.MatRep

open Matrix Lines Charts Density

variable {p : ℕ} [Fact p.Prime] {ν A κ : Type} [Fintype ν] [DecidableEq ν] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ]
  [Algebra A κ] {K : LimitField p} {ρ ρ' : MatRep K.toSubgroup ν κ} {E : ImagQuad p} {S Z : Set (Place p)}
  {𝒞 : Set (Marked p)} {ℓ ℓ' : ν → κ} {H : Subgroup K.toSubgroup} {g : K.toSubgroup}

theorem seesPairs_coset (hp : p ≠ 2) (hρ : ρ.IsRep A S) (hH : IsDeepCoset S H g) (h1 : SahLemmaHypotheses ρ.lin H)
    (h2 : SahLemmaHypotheses (ρ.tate A).lin H) (hℓ : IsLineMat 1 (ρ g) ℓ 0 0) : ρ.SeesPairs A S (coset H g) ℓ :=
  Bundle.seesPairs_coset hp hρ hH h1 h2 hℓ (X := ∅) (by simp) fun _ a _ _ _ => a

theorem SeesPairs.exists_galVec_ne_zero (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z)
    (hρ : ρ.IsRep A S) (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ρ.galVec A S Z Q (fun _ => ℓ) (sel Finset.univ) ≠ 0 :=
  Bundle.exists_galVec_ne_zero h𝒞 hp hZ hρ reg reg'

theorem SeesPairs.exists_kill_unramified (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z)
    (hρ : ρ.IsRep A S) {w : Marked p} (hw : w.IsDeep K) (hwI : w.w.I ≤ K) (hwZ : w.w ∈ Z)
    (reg : ∀ v ∈ Z \ w.w.prime K, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) (Z \ w.w.prime K), (∃ x, h (inK K w.τ) = ρ (inK K w.τ) *ᵥ x - x) →
        (∀ i, ℓ ⬝ᵥ h (inK K (Q i).φ) = 0) → ∃ x, ∀ g, h g = ρ g *ᵥ x - x :=
  Bundle.exists_kill_unramified h𝒞 hp hZ hρ hw hwI hwZ reg reg'

theorem exists_not_proportional (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hH : IsDeepCoset S H g)
    (hρ : ρ.IsRep A S) (hρ' : ρ'.IsRep A S)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥ ∧ localInv ρ'.lin v = ⊥)
    (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥ ∧ localInv (ρ'.tate A).lin v = ⊥)
    (hS : ∀ i, SahLemmaHypotheses (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin H) (hD : Distinct fun i => (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin)
    (hF : FrobeniusFree fun i => (![ρ, ρ.tate A, ρ', ρ'.tate A] i).lin)
    (hℓ : IsLineMat 1 (ρ g) ℓ 0 0) (hℓ' : IsLineMat 1 (ρ' g) ℓ' 0 0) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ coset H g) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ρ'.Lined A E S Z Q (fun _ => ℓ') ∧
      ¬ ∃ u : κ, ∀ J, ρ.galVec A S Z Q (fun _ => ℓ) (sel J) = u * ρ'.galVec A S Z Q (fun _ => ℓ') (sel J) :=
  Bundle.exists_not_proportional hp hZ hH hρ hρ' reg reg' hS hD hF hℓ hℓ'

end ArtinSoluble.MatRep
