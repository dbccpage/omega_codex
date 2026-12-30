import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
namespace ArtinSoluble.L.Fix
open Lines Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {ι ν R : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  (A : Type) [CommRing A] [CommRing R] [Algebra A R] (W : MatRep K.toSubgroup ν R) (S : Set (Place p))
  (Q : ι → Marked p) (ℓ : ι → ν → R)

structure IsKolyvaginClasses (Θ : R) (κ : ι → K.toSubgroup → ν → R) : Prop where
  mem : ∀ i, κ i ∈ W.cocycles A (S ∪ primes K Q)
  s : ∀ i j, sf K.toSubgroup Q ℓ (κ i) (.inl j) = if j = i then Θ else 0
  strict : ∀ z ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) S,
    Θ • z - ∑ i, sf K.toSubgroup Q ℓ z (.inl i) • κ i ∈ LinearMap.range (cobd W.lin)

structure Rigid : Prop where
  dual : (W.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (primes K Q) ≤ LinearMap.range (cobd (W.tate A).lin)
  unique : ∀ κ, IsKolyvaginClasses A W S Q ℓ 0 κ → (∀ i, sf K.toSubgroup Q ℓ (κ i) (.inr i) = 0) →
    ∀ i, κ i ∈ LinearMap.range (cobd W.lin)

def acc (K : LimitField p) (𝒞 : Set (Marked p)) : Set (𝔾 p) :=
  {g | ∀ T, IsPrimeSet K.toSubgroup T → g ∈ closure (Marked.φ '' {q ∈ 𝒞 | q.w ∉ T})}

def Thick (K : LimitField p) (N : Subgroup (𝔾 p)) (𝒞 : Set (Marked p)) : Prop :=
  ∃ (γ : 𝔾 p) (U : LimitField p), ∀ x ∈ ⁅N, K.toSubgroup⁆, x ∈ U → x * γ ∈ acc K 𝒞

structure Like (K : LimitField p) (S₀ S : Set (Place p)) (γ : 𝔾 p) (q : Marked p) : Prop where
  deep : q.IsDeep K
  le : q.w.D ≤ K
  notMem : q.w ∉ S₀ ∪ S
  frob : γ⁻¹ * q.φ ∈ ramKer K S₀
  cl : cl K S q.φ = cl K S γ

@[simps] noncomputable def up (f : ℕ) (q : Marked p) : Marked p := ⟨q.w, q.τ, q.φ ^ f⟩

end ArtinSoluble.L.Fix
