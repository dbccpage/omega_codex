import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section Alg
variable {Y : Type} (wt : Y → ℕ)

abbrev T (Y : Type) : Type := FreeAlgebra (ZMod l) Y

def word (w : FreeMonoid Y) : T l Y := FreeMonoid.lift (FreeAlgebra.ι (ZMod l)) w

def deg (w : FreeMonoid Y) : ℕ := (w.toList.map wt).sum

def HomogeneousSubmodule₂ (n : ℕ) : Submodule (ZMod l) (T l Y) :=
  Submodule.span (ZMod l) {t : T l Y | ∃ w : FreeMonoid Y, deg wt w = n ∧ t = word l w}

def J (n : ℕ) : Submodule (ZMod l) (T l Y) :=
  Submodule.span (ZMod l) {t : T l Y | ∃ w : FreeMonoid Y, n ≤ deg wt w ∧ t = word l w}

def J2 (n : ℕ) : Submodule (ZMod l) (T l Y ⊗[ZMod l] T l Y) :=
  Submodule.span (ZMod l) {t : T l Y ⊗[ZMod l] T l Y |
    ∃ w w' : FreeMonoid Y, n ≤ deg wt w + deg wt w' ∧ t = word l w ⊗ₜ[ZMod l] word l w'}

def cop (Y : Type) : T l Y →ₐ[ZMod l] T l Y ⊗[ZMod l] T l Y :=
  FreeAlgebra.lift (ZMod l) fun y : Y =>
    FreeAlgebra.ι (ZMod l) y ⊗ₜ[ZMod l] (1 : T l Y) + (1 : T l Y) ⊗ₜ[ZMod l] FreeAlgebra.ι (ZMod l) y

def Prim (u : T l Y) : Prop :=
  cop l Y u = u ⊗ₜ[ZMod l] (1 : T l Y) + (1 : T l Y) ⊗ₜ[ZMod l] u

def IsLocallyFinitePositiveWeight : Prop := (∀ y : Y, 1 ≤ wt y) ∧ ∀ n : ℕ, {y : Y | wt y ≤ n}.Finite
end Alg

def br {A : Type} [Ring A] (u v : A) : A := u * v - v * u

section Grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def IsProcyclicSubgroup (H : Subgroup G) : Prop := ∃ x : G, H = (Subgroup.zpowers x).topologicalClosure

def Der (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup G :=
  (commutator G).topologicalClosure

def Tr (φ : G →* G) : Prop :=
  ∀ t : G →* Multiplicative (ZMod l), IsLocallyConstant t → ∀ x : G, t (φ x) = t x

structure Lead {Y : Type} (wt : Y → ℕ) (K : ℕ → Subgroup G) (ld : ℕ → G → T l Y) : Prop where
  one : K 1 = Der G
  anti : ∀ n : ℕ, 1 ≤ n → K (n + 1) ≤ K n
  normal : ∀ n : ℕ, 1 ≤ n → (K n).Normal
  closed : ∀ n : ℕ, 1 ≤ n → IsClosed (K n : Set G)
  sep : ∀ x : G, (∀ n : ℕ, 1 ≤ n → x ∈ K n) → x = 1
  hom : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, ld n g ∈ HomogeneousSubmodule₂ l wt n
  add : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, ∀ h ∈ K n, ld n (g * h) = ld n g + ld n h
  ker : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, (ld n g = 0 ↔ g ∈ K (n + 1))
  conj : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, ∀ x : G, ld n (x * g * x⁻¹) = ld n g
  comm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ g ∈ K m, ∀ h ∈ K n,
    g * h * g⁻¹ * h⁻¹ ∈ K (m + n) ∧ ld (m + n) (g * h * g⁻¹ * h⁻¹) = br (ld m g) (ld n h)
  pow : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, g ^ l ∈ K (n * l) ∧ ld (n * l) (g ^ l) = ld n g ^ l
  prim : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, Prim l (ld n g)
  char : ∀ φ : G →* G, Continuous φ → ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, φ g ∈ K n
  triv : ∀ φ : G →* G, Continuous φ → Tr l φ → ∀ n : ℕ, 1 ≤ n → ∀ g ∈ K n, ld n (φ g) = ld n g

def Cen {P : Type} [Group P] (act : P →* MulAut G) {ι : Type} (B : ι → Subgroup G)
    (U M C : Subgroup G) : Prop :=
  IsOpen (M : Set G) ∧ M.Normal ∧ M ≤ C ∧ C ≤ U ∧ M.relIndex C = l ∧
    (∀ c ∈ C, ∀ g : G, g * c * g⁻¹ * c⁻¹ ∈ M) ∧
    (∀ π : P, ∀ x ∈ M, act π x ∈ M) ∧ (∀ π : P, ∀ c ∈ C, act π c * c⁻¹ ∈ M) ∧
    ∀ (i : ι) (g : G), ∀ c ∈ C, ∃ b ∈ B i, c⁻¹ * (g * b * g⁻¹) ∈ M
end Grp

def SurfaceGroupMagnusLeadingForms : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], ProP l G → Surf l (⊤ : Subgroup G) →
    ∃ (Y : Type) (wt : Y → ℕ) (K : ℕ → Subgroup G) (ld : ℕ → G → T l Y), IsLocallyFinitePositiveWeight wt ∧ Lead l wt K ld

def InvariantCentralInCommutator : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (P : Type) [Group P] [Finite P] (act : P →* MulAut G)
    (ι : Type) [Finite ι] (B : ι → Subgroup G) (U : Subgroup G),
    ProP l G → Surf l (⊤ : Subgroup G) → ¬ l ∣ Nat.card P → (∀ π : P, Continuous (act π)) →
    (∀ i : ι, IsClosed (B i : Set G) ∧ B i ≤ Der G ∧ ¬ IsProcyclicSubgroup (B i)) → IsOpen (U : Set G) →
    ∃ M C : Subgroup G, Cen l act B U M C

def FormStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (P : Type) [Group P] [Finite P] (act : P →* MulAut G)
    (ι : Type) [Finite ι] (B : ι → Subgroup G) (U : Subgroup G),
    ProP l G → Surf l (⊤ : Subgroup G) → ¬ l ∣ Nat.card P → (∀ π : P, Continuous (act π)) →
    (∀ i : ι, ¬ IsProcyclicSubgroup (⁅B i, B i⁆ : Subgroup G).topologicalClosure ∧ IsClosed (B i : Set G)) →
    IsOpen (U : Set G) → ∃ M C : Subgroup G, Cen l act B U M C

def InvariantCentralNonProcyclic : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] (act : Φ →* MulAut G) (N : Subgroup Φ)
    (ι : Type) [Finite ι] (B : ι → Subgroup G) (U : Subgroup G),
    ProP l G → Surf l (⊤ : Subgroup G) → N.Normal → ¬ l ∣ N.index →
    (∀ π ∈ N, Tr l (act π).toMonoidHom) → (∀ π : Φ, Continuous (act π)) →
    (∀ i : ι, IsClosed (B i : Set G) ∧ ¬ IsProcyclicSubgroup (B i)) → IsOpen (U : Set G) →
    ∃ M C : Subgroup G, Cen l act B U M C

def NonProcyclicMeetsCommutator : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], ProP l G → Surf l (⊤ : Subgroup G) →
    ∀ B : Subgroup G, IsClosed (B : Set G) → ¬ IsProcyclicSubgroup B → ¬ IsProcyclicSubgroup (B ⊓ Der G)

def ExistsCompleteCurveInstance : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], Surf l (⊤ : Subgroup G) → ¬ IsProcyclicSubgroup (Der G)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
