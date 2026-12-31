import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateDefs

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TTate

def DSq : Prop :=
  ∀ (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ) (f : Coch G M n), d (n + 1) (d n f) = 0

def RestrictionCommutesWithDifferential : Prop :=
  ∀ (G H M : Type) [Group G] [Group H] [AddCommGroup M] [DistribMulAction G M] (φ : H →* G) (n : ℕ) (f : Coch G M n),
    letI : DistribMulAction H M := DistribMulAction.compHom M φ
    res φ (d n f) = d n (res φ f)

def CupLeibniz : Prop :=
  ∀ (G M M' M'' : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] [AddCommGroup M'] [DistribMulAction G M']
    [AddCommGroup M''] [DistribMulAction G M''] (β : M →+ M' →+ M''), Equivariant (G := G) β →
  ∀ (a b : ℕ) (f : Coch G M a) (f' : Coch G M' b),
    d (a + b) (cup β f f') =
      (fun g => cup β (d a f) f' (g ∘ Fin.cast (by omega : a + 1 + b = a + b + 1))) +
        (-1 : ℤ) ^ a • (fun g => cup β f (d b f') (g ∘ Fin.cast (by omega : a + (b + 1) = a + b + 1)))

def CarryCocycle : Prop :=
  ∀ (C : Type) [Group C] (c : C) (N : ℕ), IsGen c N →
    letI : DistribMulAction C ℤ := DistribMulAction.compHom ℤ (1 : C →* Unit)
    IsCocycle (G := C) (M := ℤ) (n := 2) fun a => carry c N (a 0) (a 1)

def UPowCocycle : Prop :=
  ∀ (C M : Type) [Group C] [AddCommGroup M] [DistribMulAction C M] (c : C) (N j : ℕ), IsGen c N →
    ∀ m : M, (∀ s : C, s • m = m) → IsCocycle (uPow c N j m)

def Periodic : Prop :=
  ∀ (C M : Type) [Group C] [AddCommGroup M] [DistribMulAction C M] (c : C) (N j : ℕ), IsGen c N → 1 ≤ j →
    (∀ f : Coch C M (2 * j), IsCocycle f → ∃ m : M, (∀ s : C, s • m = m) ∧ Cohom f (uPow c N j m)) ∧
    (∀ m : M, (∀ s : C, s • m = m) → (IsCobound (uPow c N j m) ↔ ∃ x : M, m = ∑ a ∈ Finset.range N, c ^ a • x))

def ContFinite : Prop :=
  ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup M] [DistribMulAction G M], Smooth (G := G) M →
  ∀ (n : ℕ) (f : Coch G M n), IsContCocycle f →
    ∃ (U : OpenNormalSubgroup G) (f' : Coch G M n), ContCohom f f' ∧
      (∀ g g' : Fin n → G, (∀ i, (g i)⁻¹ * g' i ∈ U) → f' g = f' g') ∧ ∀ g, ∀ u ∈ U, u • f' g = f' g

end ArtinGalois.TTate
