import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateDefs

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.TTate

section Cx
variable (C : Type) [Group C]

structure EquivariantCellComplex (Cell : Type) [MulAction C Cell] : Type where
  dim : Cell → ℕ
  face : Cell → Cell → Prop
  inc : Cell → Cell → ℤ
  face_refl : ∀ σ, face σ σ
  face_trans : ∀ a b e, face a b → face b e → face a e
  fin_faces : ∀ σ, {τ | face τ σ}.Finite
  finite_cofaces : ∀ τ, {σ | face τ σ}.Finite
  inc_face : ∀ σ τ, inc σ τ ≠ 0 → face τ σ ∧ dim σ = dim τ + 1
  dd : ∀ σ ρ, ∑ᶠ τ, inc σ τ * inc τ ρ = 0
  fin_dim : ∃ D : ℕ, ∀ σ, dim σ ≤ D
  dim_smul : ∀ (g : C) σ, dim (g • σ) = dim σ
  face_smul : ∀ (g : C) τ σ, face (g • τ) (g • σ) ↔ face τ σ
  inc_smul : ∀ (g : C) σ τ, inc (g • σ) (g • τ) = inc σ τ

variable {C} {Cell : Type} [MulAction C Cell]

def EquivariantCellComplex.Closed (X : EquivariantCellComplex C Cell) (A : Set Cell) : Prop := ∀ σ ∈ A, ∀ τ, X.face τ σ → τ ∈ A

def Stable (C : Type) [Group C] {Cell : Type} [MulAction C Cell] (A : Set Cell) : Prop := ∀ (g : C) σ, σ ∈ A → g • σ ∈ A

def Fix (H : Subgroup C) : Set Cell := {σ | ∀ h ∈ H, h • σ = σ}

abbrev stab (C : Type) [Group C] {Cell : Type} [MulAction C Cell] (σ : Cell) : Subgroup C := MulAction.stabilizer C σ

variable (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

structure Sys : Type where
  res : Cell → Cell → M →ₗ[R] M
  res_refl : ∀ σ, res σ σ = LinearMap.id
  res_trans : ∀ a b e, X.face a b → X.face b e → res e b ∘ₗ res b a = res e a
  tr : C → Cell → M →ₗ[R] M
  tr_one : ∀ σ, tr 1 σ = LinearMap.id
  tr_mul : ∀ (g h : C) σ, tr (g * h) σ = tr g (h • σ) ∘ₗ tr h σ
  tr_res : ∀ (g : C) τ σ, X.face τ σ → tr g σ ∘ₗ res σ τ = res (g • σ) (g • τ) ∘ₗ tr g τ
  stalk : Cell → Submodule R M
  res_stalk : ∀ τ σ, X.face τ σ → ∀ m ∈ stalk τ, res σ τ m ∈ stalk σ
  tr_stalk : ∀ (g : C) σ, ∀ m ∈ stalk σ, tr g σ m ∈ stalk (g • σ)

structure EquivariantLocalSystem extends Sys X R M where
  back : Cell → Cell → M →ₗ[R] M
  back_res : ∀ τ σ, X.face τ σ → back σ τ ∘ₗ res σ τ = LinearMap.id ∧ res σ τ ∘ₗ back σ τ = LinearMap.id
  back_stalk : ∀ τ σ, X.face τ σ → ∀ m ∈ stalk σ, back σ τ m ∈ stalk τ

variable {X R M}

@[nolint unusedArguments] def Fn (_F : Sys X R M) : Type := Cell → M

instance (F : Sys X R M) : AddCommGroup (Fn F) := inferInstanceAs (AddCommGroup (Cell → M))
instance (F : Sys X R M) : Module R (Fn F) := inferInstanceAs (Module R (Cell → M))

def act (F : Sys X R M) (g : C) (f : Fn F) : Fn F := fun σ => F.tr g (g⁻¹ • σ) (f (g⁻¹ • σ))

instance (F : Sys X R M) : DistribMulAction C (Fn F) where
  smul := act F
  one_smul f := by funext σ; show F.tr 1 _ _ = _; simp [F.tr_one]
  mul_smul g h f := by
    funext σ
    show F.tr (g * h) ((g * h)⁻¹ • σ) (f ((g * h)⁻¹ • σ)) = F.tr g (g⁻¹ • σ) (F.tr h (h⁻¹ • g⁻¹ • σ) (f (h⁻¹ • g⁻¹ • σ)))
    rw [F.tr_mul, mul_inv_rev, mul_smul, LinearMap.comp_apply, smul_inv_smul]
  smul_zero g := by funext σ; show F.tr g _ 0 = 0; simp
  smul_add g f f' := by funext σ; show F.tr g _ (f _ + f' _) = F.tr g _ (f _) + F.tr g _ (f' _); simp

def cob (F : Sys X R M) (f : Fn F) : Fn F := fun σ => ∑ᶠ τ, X.inc σ τ • F.res σ τ (f τ)

def bd (F : EquivariantLocalSystem X R M) (c : Fn F.toSys) : Fn F.toSys := fun τ =>
  (-1 : ℤ) ^ X.dim τ • ∑ᶠ σ, X.inc σ τ • F.back σ τ (c σ)

structure Cplx (F : Sys X R M) : Type where
  deg : Cell → ℤ
  δ : Fn F → Fn F

def cochains (F : Sys X R M) : Cplx F := ⟨fun σ => X.dim σ, cob F⟩

def chains (F : EquivariantLocalSystem X R M) : Cplx F.toSys := ⟨fun σ => -(X.dim σ : ℤ), bd F⟩

variable {F : Sys X R M}

abbrev EquivariantCochain (F : Sys X R M) : Type := ∀ a : ℕ, Coch C (Fn F) a

def IsDeg (K : Cplx F) (n : ℤ) (f : EquivariantCochain F) : Prop := ∀ a g σ, f a g σ ≠ 0 → (a : ℤ) + K.deg σ = n

def TotalDifferential₃ (K : Cplx F) (f : EquivariantCochain F) : EquivariantCochain F
  | 0 => fun g => K.δ (f 0 g)
  | a + 1 => d a (f a) + (-1 : ℤ) ^ (a + 1) • fun g => K.δ (f (a + 1) g)

def closedSupp : Set (Set Cell) := Set.univ
def compactSupp : Set (Set Cell) := {S | S.Finite}
def suppIn (A : Set Cell) : Set (Set Cell) := {S | S ⊆ A}

def InSupp (Φ : Set (Set Cell)) (f : EquivariantCochain F) : Prop := ∃ S ∈ Φ, ∀ a g σ, f a g σ ≠ 0 → σ ∈ S

def InStalk (f : EquivariantCochain F) : Prop := ∀ a g σ, f a g σ ∈ F.stalk σ

def ECocycle (K : Cplx F) (Φ : Set (Set Cell)) (n : ℤ) (f : EquivariantCochain F) : Prop :=
  IsDeg K n f ∧ InSupp Φ f ∧ InStalk f ∧ TotalDifferential₃ K f = 0

def IsEquivariantCoboundary (K : Cplx F) (Φ : Set (Set Cell)) (n : ℤ) (f : EquivariantCochain F) : Prop :=
  ∃ b : EquivariantCochain F, IsDeg K (n - 1) b ∧ InSupp Φ b ∧ InStalk b ∧ TotalDifferential₃ K b = f

def uMul (c : C) (N : ℕ) (f : EquivariantCochain F) : EquivariantCochain F
  | 0 => 0
  | 1 => 0
  | a + 2 => fun g => carry c N (g ⟨a, by omega⟩) (g ⟨a + 1, by omega⟩) • f a (fun j => g ⟨j.val, by omega⟩)

def TateZero (K : Cplx F) (Φ : Set (Set Cell)) (c : C) (N : ℕ) (n : ℤ) (f : EquivariantCochain F) : Prop :=
  ∃ k : ℕ, IsEquivariantCoboundary K Φ (n + 2 * k) ((uMul c N)^[k] f)

def TateEq (K : Cplx F) (Φ : Set (Set Cell)) (c : C) (N : ℕ) (n : ℤ) (k k' : ℕ) (f f' : EquivariantCochain F) : Prop :=
  TateZero K Φ c N (n + 2 * (k + k')) ((uMul c N)^[k'] f - (uMul c N)^[k] f')

def const (φ : Fn F) : EquivariantCochain F
  | 0 => fun _ => φ
  | _ + 1 => 0

def EquivariantCellComplex.Regular (X : EquivariantCellComplex C Cell) : Prop := ∀ (g : C) σ, g • σ = σ → ∀ τ, X.face τ σ → g • τ = τ

def IsReps (C : Type) [Group C] {Cell : Type} [MulAction C Cell] (E : Set Cell) (r : Finset Cell) : Prop := ↑r ⊆ E ∧ ∀ e ∈ E, ∃! s, s ∈ r ∧ ∃ g : C, g • s = e

@[reducible] def trivAct (C R : Type) [Group C] [CommRing R] : DistribMulAction C R := DistribMulAction.compHom R (1 : C →* ℕ)

def restr (A : Set Cell) (f : EquivariantCochain F) : EquivariantCochain F := fun a g σ => if σ ∈ A then f a g σ else 0

def InducedAt (F : Sys X R M) (σ : Cell) : Prop :=
  ∃ M₀ : Submodule R M, M₀ ≤ F.stalk σ ∧ ∀ m ∈ F.stalk σ, ∃! x : stab C σ → M₀, (Set.Finite {h | x h ≠ 0}) ∧ ∑ᶠ h : stab C σ, F.tr (h : C) σ (x h) = m

end Cx

section Pair
variable {C Cell : Type} [Group C] [MulAction C Cell] {X : EquivariantCellComplex C Cell} {R M M' : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

structure Pairing (F : EquivariantLocalSystem X R M) (F' : Sys X R M') where
  β : M →ₗ[R] M' →ₗ[R] R
  flat : ∀ τ σ, X.face τ σ → ∀ m m', β (F.back σ τ m) m' = β m (F'.res σ τ m')
  inv : ∀ (g : C) σ m m', β (F.tr g σ m) (F'.tr g σ m') = β m m'

def pair {F : EquivariantLocalSystem X R M} {F' : Sys X R M'} (P : Pairing F F') (s : ℕ) (c : Fn F.toSys) (f : Fn F') : R :=
  ∑ᶠ σ, (-1 : ℤ) ^ (s * X.dim σ) • P.β (c σ) (f σ)

def integ {F : EquivariantLocalSystem X R M} {F' : Sys X R M'} (P : Pairing F F') (Φ : EquivariantCochain F.toSys) (Ξ : EquivariantCochain F') (n : ℕ) :
    (Fin n → C) → R := fun g =>
  ∑ a : Fin (n + 1), pair P (n - a) (Φ a fun j => g ⟨j.val, by omega⟩)
    ((List.ofFn fun j : Fin a => g ⟨j.val, by omega⟩).prod • Ξ (n - a) fun j => g ⟨a + j.val, by omega⟩)

end Pair
end ArtinGalois.TSpace
