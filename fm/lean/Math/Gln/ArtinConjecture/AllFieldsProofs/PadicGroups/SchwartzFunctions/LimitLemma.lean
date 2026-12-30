import Mathlib
set_option autoImplicit false
open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Lim.IsSch (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (f : G → M) : Prop :=
  (∀ x, ∀ n ∈ N, f (x * n) = f x) ∧ (∀ x (τ : T₀), f (x * (τ : G)) = ((lam τ : Rˣ) : R) • f x) ∧
  IsLocallyConstant f ∧ ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → x ∈ C * (N : Set G)

def Lim.rt (s : G) (f : G → M) : G → M := fun x => f (x * s)

def Lim.ext (φ : G →₀ (G → M)) : G → M := φ.sum fun g v x => v (g⁻¹ * x)

def Lim.piece (J N : Subgroup G) (t h : G) (v : G → M) : G → M :=
  ((J : Set G) * (N : Set G)).indicator fun y => v (h * y * t⁻¹)

def Lim.up (J N : Subgroup G) (t : G) (S : Finset G) (φ : G →₀ (G → M)) : G →₀ (G → M) :=
  φ.sum fun g v => ∑ m ∈ S, Finsupp.single (g * (m * t)) (Lim.piece J N t (m * t) v)

def Lim.rel (J : Subgroup G) (V : Submodule R (G → M)) : Submodule R (G →₀ (G → M)) :=
  Submodule.span R {x | ∃ (g j : G) (v : G → M), j ∈ J ∧ v ∈ V ∧
    x = Finsupp.single (g * j) v - Finsupp.single g (fun y => v (j⁻¹ * y))}

structure Lim.Hyp (N Nm T₀ J : Subgroup G) (t : G) (S : Finset G) (lam : T₀ →* Rˣ) (V : Submodule R (G → M)) : Prop where
  closedN : IsClosed (N : Set G)
  isClosed_oppUnipotent : IsClosed (Nm : Set G)
  openJ : IsOpen (J : Set G)
  compactJ : IsCompact (J : Set G)
  compactT : IsCompact (T₀ : Set G)
  TorusLeCompact : T₀ ≤ J
  iwahori : ∀ j ∈ J, ∃ a ∈ J ⊓ Nm, ∃ τ ∈ T₀, ∃ n ∈ J ⊓ N, j = a * τ * n
  opp : ∀ a ∈ Nm, ∀ τ ∈ T₀, ∀ n ∈ N, a = τ * n → a = 1
  normT : ∀ τ ∈ T₀, ∀ n ∈ N, τ * n * τ⁻¹ ∈ N
  normN : ∀ n, n ∈ N ↔ t * n * t⁻¹ ∈ N
  normalizes_oppUnipotent : ∀ a, a ∈ Nm ↔ t * a * t⁻¹ ∈ Nm
  commT : ∀ τ ∈ T₀, t * τ = τ * t
  contr : ∀ a ∈ J ⊓ Nm, t * a * t⁻¹ ∈ J ⊓ Nm
  contr1 : ∀ a, (∀ l : ℕ, t⁻¹ ^ l * a * t ^ l ∈ J ⊓ Nm) → a = 1
  expN : ∀ n ∈ J ⊓ N, t⁻¹ * n * t ∈ J ⊓ N
  exhaust : ∀ n ∈ N, ∃ l : ℕ, t⁻¹ ^ l * n * t ^ l ∈ J
  repsIn : ∀ m ∈ S, m ∈ J ⊓ Nm
  reps : ∀ a ∈ J ⊓ Nm, ∃! m, m ∈ S ∧ t⁻¹ * (m⁻¹ * a) * t ∈ J ⊓ Nm
  supp : ∀ v ∈ V, ∀ y, v y ≠ 0 → y ∈ (J : Set G) * (N : Set G)
  InvariantUnderN : ∀ v ∈ V, ∀ y, ∀ n ∈ N, v (y * n) = v y
  TorusCharacter : ∀ v ∈ V, ∀ y (τ : T₀), v (y * (τ : G)) = ((lam τ : Rˣ) : R) • v y
  lc : ∀ v ∈ V, IsLocallyConstant v
  CompactSubgroupStable : ∀ v ∈ V, ∀ j ∈ J, (fun y => v (j⁻¹ * y)) ∈ V
  HeckePieceStable : ∀ v ∈ V, ∀ m ∈ S, Lim.piece J N t (m * t) v ∈ V
  basic : ∀ c : M, ∃ v ∈ V, ∀ a ∈ J ⊓ Nm, ∀ τ : T₀, v (a * (τ : G)) = ((lam τ : Rˣ) : R) • c

def ZeroExtensionWellDefined : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (N Nm T₀ J : Subgroup G) (t : G) (S : Finset G) (lam : T₀ →* Rˣ)
    (V : Submodule R (G → M)), Lim.Hyp N Nm T₀ J t S lam V →
    (∀ φ ∈ Lim.rel J V, Lim.ext φ = 0) ∧
    (∀ φ ∈ Lim.rel J V, Lim.up J N t S φ ∈ Lim.rel J V) ∧
    (∀ φ : G →₀ (G → M), (∀ g, φ g ∈ V) →
      Lim.ext (Lim.up J N t S φ) = Lim.rt t⁻¹ (Lim.ext φ) ∧ Lim.IsSch N T₀ lam (Lim.ext φ))

def ZeroExtensionLimitSurjective : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (N Nm T₀ J : Subgroup G) (t : G) (S : Finset G) (lam : T₀ →* Rˣ)
    (V : Submodule R (G → M)), Lim.Hyp N Nm T₀ J t S lam V →
    (∀ f : G → M, Lim.IsSch N T₀ lam f →
      ∃ (l : ℕ) (φ : G →₀ (G → M)), (∀ g, φ g ∈ V) ∧ Lim.ext φ = Lim.rt (t⁻¹ ^ l) f) ∧
    (∀ φ : G →₀ (G → M), (∀ g, φ g ∈ V) → Lim.ext φ = 0 → ∃ l : ℕ, (Lim.up J N t S)^[l] φ ∈ Lim.rel J V)

end ArtinAllFieldsProofs.P3_11
