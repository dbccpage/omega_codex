import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.Defs
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.TTate

section Defs
variable {C Cell : Type} [Group C] [MulAction C Cell] {X : EquivariantCellComplex C Cell} {R M : Type} [CommRing R] [AddCommGroup M]
  [Module R M]

def Good {F : Sys X R M} (K : Cplx F) : Prop :=
  (∀ f f' : Fn F, K.δ (f + f') = K.δ f + K.δ f') ∧ (∀ (g : C) (f : Fn F), K.δ (g • f) = g • K.δ f) ∧
  (∀ f : Fn F, K.δ (K.δ f) = 0) ∧ (∀ (f : Fn F) σ, K.δ f σ ≠ 0 → ∃ τ, f τ ≠ 0 ∧ K.deg σ = K.deg τ + 1) ∧
  (∀ f : Fn F, (∀ σ, f σ ∈ F.stalk σ) → ∀ σ, K.δ f σ ∈ F.stalk σ) ∧ (∀ (g : C) σ, K.deg (g • σ) = K.deg σ)

def cyc (F : Sys X R M) (c : C) (N : ℕ) (v : Cell) (m : M) : EquivariantCochain F
  | 1 => fun g => Pi.single v (∑ i ∈ Finset.range (idx c N (g 0)), F.tr (c ^ i) v m)
  | _ => 0

def IsCone (X : EquivariantCellComplex C Cell) (v : Cell) : Prop :=
  X.dim v = 0 ∧ (∀ g : C, g • v = v) ∧ (∀ e, e ≠ v → X.dim e = 1 ∧ X.inc e v = 1 ∧ ∀ g : C, g • e = e → g = 1) ∧
  (∀ τ σ, X.face τ σ ↔ τ = σ ∨ τ = v) ∧ (∀ σ τ, X.inc σ τ ≠ 0 → σ ≠ v ∧ τ = v)

def IsPlane (X : EquivariantCellComplex C Cell) (c : C) (N a : ℕ) (v : Cell) (ray sec : ZMod N → Cell) : Prop :=
  Nat.Coprime a N ∧ Function.Injective ray ∧ Function.Injective sec ∧ (∀ i, ray i ≠ v ∧ sec i ≠ v) ∧
  (∀ i j, ray i ≠ sec j) ∧ (∀ σ, σ = v ∨ (∃ i, σ = ray i) ∨ ∃ i, σ = sec i) ∧
  X.dim v = 0 ∧ (∀ i, X.dim (ray i) = 1 ∧ X.dim (sec i) = 2) ∧
  (∀ i, X.inc (ray i) v = 1 ∧ X.inc (sec i) (ray i) = 1 ∧ X.inc (sec i) (ray (i + 1)) = -1) ∧
  (∀ σ τ, X.inc σ τ ≠ 0 → (∃ i, σ = ray i ∧ τ = v) ∨ ∃ i, σ = sec i ∧ (τ = ray i ∨ τ = ray (i + 1))) ∧
  (∀ τ σ, X.face τ σ ↔ τ = σ ∨ τ = v ∨ ∃ i, σ = sec i ∧ (τ = ray i ∨ τ = ray (i + 1))) ∧
  c • v = v ∧ (∀ i, c • ray i = ray (i + a) ∧ c • sec i = sec (i + a))

def IsPush (F : EquivariantLocalSystem X R M) (c : C) (N : ℕ) (A : Set Cell) (D : ℕ) (φ : Fn F.toSys) (k : ℕ) (y : EquivariantCochain F.toSys) :
    Prop :=
  ECocycle (chains F) (suppIn A) (-(D : ℤ) + 2 * k) y ∧ TateEq (chains F) closedSupp c N (-(D : ℤ)) 0 k (const φ) y

def IsInvCycle (F : EquivariantLocalSystem X R M) (D : ℕ) (φ : Fn F.toSys) : Prop :=
  (∀ g : C, g • φ = φ) ∧ bd F φ = 0 ∧ ∀ σ, φ σ ≠ 0 → X.dim σ = D

end Defs

def CochainsGood : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : Sys X R M), Good (cochains F)

def ChainsGood : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : EquivariantLocalSystem X R M), Good (chains F)

def TotalDifferentialSqZero : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : Sys X R M) (K : Cplx F), Good K → ∀ f : EquivariantCochain F, TotalDifferential₃ K (TotalDifferential₃ K f) = 0

def TotalDifferentialDegree : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : Sys X R M) (K : Cplx F), Good K → ∀ (n : ℤ) (f : EquivariantCochain F),
    (IsDeg K n f → IsDeg K (n + 1) (TotalDifferential₃ K f)) ∧ (InStalk f → InStalk (TotalDifferential₃ K f))

def MulUCommutesTotalDifferential : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : Sys X R M) (K : Cplx F), Good K → ∀ (c : C) (N : ℕ), IsGen c N →
    ∀ f : EquivariantCochain F, TotalDifferential₃ K (uMul c N f) = uMul c N (TotalDifferential₃ K f)

def InducedAcyclic : Prop :=
  ∀ (C A : Type) [Group C] [AddCommGroup A] [DistribMulAction C A] (c : C) (N : ℕ), IsGen c N →
    (∃ A₀ : AddSubgroup A, ∀ m : A, ∃! x : C → A₀, ∑ᶠ h : C, h • (x h : A) = m) →
    ∀ (n : ℕ) (f : Coch C A (n + 1)), IsCocycle f → IsCobound f

def TateVanishCoch : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : Sys X R M) (c : C) (N : ℕ), IsGen c N → (∀ σ, InducedAt F σ) →
    ∀ Φ ∈ ({closedSupp, compactSupp} : Set (Set (Set Cell))), ∀ (n : ℤ) (f : EquivariantCochain F),
      ECocycle (cochains F) Φ n f → TateZero (cochains F) Φ c N n f

def TateVanishChains : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : EquivariantLocalSystem X R M) (c : C) (N : ℕ), IsGen c N → (∀ σ, InducedAt F.toSys σ) →
    ∀ Φ ∈ ({closedSupp, compactSupp} : Set (Set (Set Cell))), ∀ (n : ℤ) (f : EquivariantCochain F.toSys),
      ECocycle (chains F) Φ n f → TateZero (chains F) Φ c N n f

def PushFix : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : EquivariantLocalSystem X R M) (p m : ℕ) (c : C), p.Prime → 1 ≤ m → IsGen c (p ^ m) → X.Regular →
    (∀ σ, F.stalk σ = ⊤) → ∀ (D : ℕ) (φ : Fn F.toSys), IsInvCycle F D φ →
    let A : Set Cell := Fix (Subgroup.zpowers (c ^ p ^ (m - 1)))
    (∃ k y, IsPush F c (p ^ m) A D φ k y) ∧
    ∀ k k' y y', IsPush F c (p ^ m) A D φ k y → IsPush F c (p ^ m) A D φ k' y' →
      TateEq (chains F) (suppIn A) c (p ^ m) (-(D : ℤ)) k k' y y'

def IntegFix : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M M' : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (F : EquivariantLocalSystem X R M) (F' : Sys X R M') (P : Pairing F F')
    (p m : ℕ) (c : C), p.Prime → 1 ≤ m → IsGen c (p ^ m) → X.Regular → (∀ σ, F.stalk σ = ⊤) →
    ∀ (D : ℕ) (φ : Fn F.toSys), IsInvCycle F D φ →
    let A : Set Cell := Fix (Subgroup.zpowers (c ^ p ^ (m - 1)))
    ∀ (k : ℕ) (y : EquivariantCochain F.toSys), IsPush F c (p ^ m) A D φ k y →
    ∀ (i : ℤ) (Ξ : EquivariantCochain F'), ECocycle (cochains F') compactSupp (D + i) Ξ →
    ∀ n : ℕ, (n : ℤ) = i + 2 * k →
      ∃ j : ℕ, letI := trivAct C R
        IsCobound (integ P ((uMul c (p ^ m))^[j + k] (const φ)) Ξ (n + 2 * j) -
          integ P ((uMul c (p ^ m))^[j] y) (restr A Ξ) (n + 2 * j))

def IntegCocycle : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M M' : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (F : EquivariantLocalSystem X R M) (F' : Sys X R M') (P : Pairing F F')
    (s t : ℤ) (n : ℕ), (n : ℤ) = s + t → ∀ (Φ : EquivariantCochain F.toSys) (Ξ : EquivariantCochain F'),
    ECocycle (chains F) closedSupp s Φ → ECocycle (cochains F') compactSupp t Ξ →
    letI := trivAct C R
    IsCocycle (integ P Φ Ξ n) ∧ (IsEquivariantCoboundary (chains F) closedSupp s Φ → IsCobound (integ P Φ Ξ n)) ∧
      (IsEquivariantCoboundary (cochains F') compactSupp t Ξ → IsCobound (integ P Φ Ξ n))

def IntegNeg : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M M' : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (F : EquivariantLocalSystem X R M) (F' : Sys X R M') (P : Pairing F F')
    (c : C) (N : ℕ), IsGen c N → ∀ (s t : ℤ), s + t < 0 → ∀ (Φ : EquivariantCochain F.toSys) (Ξ : EquivariantCochain F'),
    ECocycle (chains F) closedSupp s Φ → ECocycle (cochains F') compactSupp t Ξ →
    ∀ (j n : ℕ), (n : ℤ) = s + t + 2 * j → letI := trivAct C R
      IsCobound (integ P ((uMul c N)^[j] Φ) Ξ n)

def ConeClass : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (F : EquivariantLocalSystem X R M) (p m : ℕ) (c : C) (v : Cell), p.Prime → 1 ≤ m → IsGen c (p ^ m) →
    IsCone X v → (∀ σ, F.stalk σ = ⊤) → ∀ φ : Fn F.toSys, IsInvCycle F 1 φ →
    ∀ r : Finset Cell, IsReps C {e | e ≠ v} r →
    ∀ (k : ℕ) (y : EquivariantCochain F.toSys), IsPush F c (p ^ m) {v} 1 φ k y →
      TateEq (chains F) (suppIn {v}) c (p ^ m) (-1) k 1 y
        (ε • cyc F.toSys c (p ^ m) v (∑ e ∈ r, F.back e v (φ e)))

def PlaneClass : Prop :=
  ∀ (C Cell : Type) [Group C] [MulAction C Cell] (X : EquivariantCellComplex C Cell) (R : Type) [CommRing R] (F : EquivariantLocalSystem X R R)
    (p m a : ℕ) (c : C) (v : Cell) (ray sec : ZMod (p ^ m) → Cell), p.Prime → 1 ≤ m → IsGen c (p ^ m) →
    IsPlane X c (p ^ m) a v ray sec → (∀ σ, F.stalk σ = ⊤) → (∀ σ τ, F.res σ τ = LinearMap.id) →
    (∀ (g : C) σ, F.tr g σ = LinearMap.id) →
    ∀ (k : ℕ) (y : EquivariantCochain F.toSys), IsPush F c (p ^ m) {v} 2 (fun σ => if ∃ i, σ = sec i then 1 else 0) k y →
      ∃ w w' t : R, w * w' = 1 + (p ^ m : ℕ) * t ∧
        TateEq (chains F) (suppIn {v}) c (p ^ m) (-2) k 1 y (const (Pi.single v w))

def ConeExists : Prop :=
  ∀ (C S : Type) [Group C] [MulAction C S] [Finite S], (∀ (g : C) (s : S), g • s = s → g = 1) →
    ∃ X : EquivariantCellComplex C (Option S), IsCone X none ∧ X.Regular

def PlaneExists : Prop :=
  ∀ (C : Type) [Group C] (c : C) (N a : ℕ), IsGen c N → 2 ≤ N → Nat.Coprime a N →
    ∃ (Cell : Type) (_ : MulAction C Cell) (X : EquivariantCellComplex C Cell) (v : Cell) (ray sec : ZMod N → Cell),
      IsPlane X c N a v ray sec ∧ X.Regular

end ArtinGalois.TSpace
