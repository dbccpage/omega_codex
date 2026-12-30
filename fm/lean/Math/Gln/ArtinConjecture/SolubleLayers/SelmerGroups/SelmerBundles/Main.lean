import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverLocalRing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OpenDetection
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

namespace ArtinSoluble.MatRep

open Matrix Lines Charts

variable {p : ℕ} [Fact p.Prime] {ι ν A R k : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing R] [Algebra A R] [Field k] [Algebra A k] [Algebra R k] [IsScalarTower A R k]
  {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {E : ImagQuad p} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R}

theorem Detects.spread (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S)
    (hℓ : ∀ i, ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i) (h0 : ∀ x, (∀ g, ρ.base k g *ᵥ x = x) → x = 0)
    (hk : (ρ.base k).Detects A S Q fun i => algebraMap R k ∘ ℓ i) :
    ∃ r : R, algebraMap R k r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      IsUnit (algebraMap R R' r) → (ρ.base R').Detects A S Q fun i => algebraMap R R' ∘ ℓ i :=
  have : CA.IsCNL A := {}
  Spread.spread (E.complex.mono hK) hS hρ hℓ h0 hk

namespace Lined

variable [IsLocalHom (algebraMap R k)] (hL : ρ.Lined A E S Z Q ℓ) (hp : p ≠ 2)
  (hk : (ρ.base k).IsBundlePoint A S Q fun i => algebraMap R k ∘ ℓ i)
include hL hp hk

theorem bundle_injective (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    {h : K.toSubgroup → ν → M} (hh : h ∈ ρ.Z1 A (S ∪ primes K Q) M)
    (hs : ∀ i, ∑ j, ℓ i j • h (inK K (Q i).τ) j = 0) (hf : ∀ i, ∑ j, ℓ i j • h (inK K (Q i).φ) j = 0) :
    ∃ x, ∀ g, h g = mvec (ρ g) x - x :=
  Bundle.local_injective hL hk M hh hs hf

theorem bundle_basis : ∃ (m : ℕ) (b : Fin m → K.toSubgroup → ν → R),
    m = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν ∧
    (∀ j, b j ∈ ρ.cocycles A (S ∪ primes K Q)) ∧ (∃ D : Matrix (Fin m) (ι ⊕ ι) R, D * (Matrix.of fun a j => sf K Q ℓ (b j) a) = 1) ∧
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M], ∀ h ∈ ρ.Z1 A (S ∪ primes K Q) M,
      ∃ (c : _ → M) (x : ν → M), ∀ g, h g = (fun n => ∑ j, b j g n • c j) + (mvec (ρ g) x - x) := by
  obtain ⟨m, b, hm, b1, -, hD, H⟩ := Bundle.local_basis hL hk (Bundle.isBalanced_star hL)
  refine ⟨m, b, hm, b1, hD, fun M _ _ _ _ h hh => ?_⟩
  obtain ⟨c, x, e⟩ := (H M h).1 hh
  exact ⟨c, x, congrFun e⟩

theorem bundle_Y : ∃ (m : ℕ) (Y : Matrix (ι ⊕ ι) (Fin m) R),
    m = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν ∧
    (∃ D : Matrix (Fin m) (ι ⊕ ι) R, D * Y = 1) ∧ ρ.lineSpace A S ∅ Q ℓ = colSpan Y ∧
    ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      (ρ.base R').lineSpace A S ∅ Q (fun i => algebraMap R R' ∘ ℓ i) = colSpan (Y.map (algebraMap R R')) :=
  Bundle.local_Y hL hk

theorem bundle_L : ∃ L : Matrix (ι ⊕ ι) ι R, (∃ D : Matrix ι (ι ⊕ ι) R, D * L = 1) ∧ (∃ a, IsUnit (pluckerVector₂ L a)) ∧
    (∃ u : Rˣ, ∀ a, ρ.galVec A S Z Q ℓ a = u * pluckerVector₂ L a) ∧ ρ.lineSpace A S Z Q ℓ = colSpan L ∧
    ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      (ρ.base R').lineSpace A S Z Q (fun i => algebraMap R R' ∘ ℓ i) = colSpan (L.map (algebraMap R R')) :=
  Bundle.local_L hL hk

theorem bundle_sup {Z' : Set (Place p)} (hZ' : IsBalanced E.star K S Z') :
    ρ.lineSpace A S Z Q ℓ ⊔ ρ.lineSpace A S Z' Q ℓ = ρ.lineSpace A S ∅ Q ℓ :=
  Bundle.local_sup hL hk hZ'

theorem bundle_onto (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {σ : Type} [Finite σ]
    (v : σ → Place p) (hv : ∀ j, v j ∈ S) (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j)
    (c : ∀ j, ↥((v j).D ⊓ K) → ν → M) (hc : ∀ j, c j ∈ (ρ.res inf_le_right).cocycleFam A ∅ M) :
    ∃ h ∈ ρ.Z1 A (S ∪ primes K Q) M, ∀ j, ∃ x, ∀ g : ↥((v j).D ⊓ K),
      h ⟨g, g.2.2⟩ = c j g + (mvec (ρ ⟨g, g.2.2⟩) x - x) :=
  Bundle.local_onto hL hk M v hv hinj c hc

end Lined

end ArtinSoluble.MatRep
