import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.OrderedChains
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Lemmas

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

abbrev IntLocalizationAway (n ℓ k : ℕ) : Type := Localization.Away ((n * ℓ ^ k : ℕ) : ℤ)

noncomputable def invN (n ℓ k : ℕ) : IntLocalizationAway n ℓ k :=
  (ℓ : IntLocalizationAway n ℓ k) ^ k * IsLocalization.Away.invSelf ((n * ℓ ^ k : ℕ) : ℤ)

noncomputable def L0 (N n ℓ k : ℕ) : AddSubgroup (Fin N → IntLocalizationAway n ℓ k) :=
  AddSubgroup.closure (Set.range fun p : Fin N × ℕ => Pi.single p.1 (invN n ℓ k ^ p.2))

def IsLat (N n ℓ k : ℕ) (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) : Prop :=
  (∀ v : Fin N → IntLocalizationAway n ℓ k, (n : IntLocalizationAway n ℓ k) • v ∈ L → v ∈ L) ∧
    ∃ a : ℕ, (∀ v ∈ L0 N n ℓ k, (ℓ : IntLocalizationAway n ℓ k) ^ a • v ∈ L) ∧
      ∀ v ∈ L, (ℓ : IntLocalizationAway n ℓ k) ^ a • v ∈ L0 N n ℓ k

abbrev LatticeVertex (N n ℓ k : ℕ) : Type := {L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k) // IsLat N n ℓ k L}

def latAdm (N n ℓ k : ℕ) : Adm (LatticeVertex N n ℓ k) where
  rel L L' := ∀ v ∈ L'.1, (ℓ : IntLocalizationAway n ℓ k) • v ∈ L.1
  mono _ _ _ _ hxx' _ hy'y h v hv := hxx' (h v (hy'y hv))

def matrixImageSubgroup {N n ℓ k : ℕ} (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) :
    AddSubgroup (Fin N → IntLocalizationAway n ℓ k) :=
  L.map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) (IntLocalizationAway n ℓ k))).toAddMonoidHom

def mulL (N n ℓ k : ℕ) : (Fin N → IntLocalizationAway n ℓ k) →+ (Fin N → IntLocalizationAway n ℓ k) :=
  DistribSMul.toAddMonoidHom (Fin N → IntLocalizationAway n ℓ k) (ℓ : IntLocalizationAway n ℓ k)

def LatInv : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    ∀ (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)),
      IsLat N n ℓ k L → IsLat N n ℓ k (matrixImageSubgroup g L)

def LatStab : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    ∀ L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k), IsLat N n ℓ k L →
      ∀ H : Subgroup (GL (Fin N) (IntLocalizationAway n ℓ k)), (∀ g ∈ H, matrixImageSubgroup g L = L) →
        ∃ f : H →* GL (Fin N) (Localization.Away ((n : ℕ) : ℤ)), Function.Injective f

def LatFin : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    ∀ (i : ℕ), Nonempty (OrderedSimplex (latAdm N n ℓ k) i) → i ≤ N

def LatClose : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    IsLat N n ℓ k (L0 N n ℓ k) ∧
    (∀ L L' : AddSubgroup (Fin N → IntLocalizationAway n ℓ k), IsLat N n ℓ k L → IsLat N n ℓ k L' →
      IsLat N n ℓ k (L ⊓ L') ∧ IsLat N n ℓ k (L ⊔ L')) ∧
    ∀ L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k), IsLat N n ℓ k L →
      IsLat N n ℓ k (L.map (mulL N n ℓ k)) ∧ IsLat N n ℓ k (L.comap (mulL N n ℓ k))

def LatAcyc : Prop :=
  ∀ (N n ℓ k : ℕ), n ≠ 0 → ℓ.Prime → ¬ ℓ ∣ n → 1 ≤ k →
    (∀ i : ℕ, LinearMap.ker (bd (latAdm N n ℓ k) i) ≤ LinearMap.range (bd (latAdm N n ℓ k) (i + 1))) ∧
    LinearMap.ker (aug (latAdm N n ℓ k)) ≤ LinearMap.range (bd (latAdm N n ℓ k) 0)

def LatAcycJoin : Prop := ChainFacesCompZero → CsHomDown → CsHomUp → LatClose → LatAcyc

def LatJoin : Prop := ChainFacesCompZero → LatInv → LatStab → LatFin → LatClose → LatAcyc → Lattice

end ArtinAllFieldsProofs.Dim
