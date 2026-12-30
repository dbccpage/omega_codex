import Mathlib
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedField F] (Λ : Type) [CommRing Λ]

structure IsTame (U : Subgroup Fˣ) : Prop where
  nontrivial : ∃ x : Fˣ, ‖(x : F)‖ < 1
  norm_eq : ∀ u ∈ U, ‖(u : F)‖ = 1
  mem : ∀ u : Fˣ, ‖(u : F) - 1‖ < 1 → u ∈ U

structure IsDeep (U : Subgroup Fˣ) : Prop extends IsTame U where
  root : ∃ n : ℕ, ‖(n : F)‖ = 1 ∧ (n : Λ) = 0 ∧ ∃ ζ ∈ U, IsPrimitiveRoot ζ n

variable (F) in
def units : Subgroup Fˣ := ((normHom : F →*₀ ℝ).toMonoidHom.comp (Units.coeHom F)).ker

def IsUniformizer (ϖ : Fˣ) : Prop := ‖(ϖ : F)‖ < 1 ∧ ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖(ϖ : F)‖

def diag : (ι → Fˣ) →* GL ι F :=
  (Units.map (Matrix.diagonalRingHom ι F).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

def perm : Equiv.Perm ι →* GL ι F := MonoidHom.toHomUnits
  { toFun := fun w => Matrix.of fun i j => if i = w j then 1 else 0
    map_one' := by ext i j; rfl
    map_mul' := fun a b => by ext i j; simp [Matrix.mul_apply]; rfl }

variable (ι F) in
def monomials : Set (GL ι F) := {g | ∃ t w, g = diag t * perm w}

def onSet (ϖ : Fˣ) (I : Finset ι) (i : ι) : Fˣ := if i ∈ I then ϖ else 1

variable (ι F) in
def maxCompact : Subgroup (GL ι F) := Subgroup.closure {g | ∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖g⁻¹.val i j‖ ≤ 1}

def hk {G : Type} [Group G] (J J' : Subgroup G) (g : G) : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ :=
  Finsupp.linearCombination Λ fun x => ∑ᶠ y ∈ MulAction.orbit J (g : G ⧸ J'), Finsupp.single (x.out • y) 1

variable [LinearOrder ι]
variable (ι) in
def iwahoriSubgroupWithDiagonal (U : Subgroup Fˣ) : Subgroup (GL ι F) := Subgroup.closure
  {g | (∀ i j, ‖g.val i j‖ ≤ 1) ∧ (∀ i j, j < i → ‖g.val i j‖ < 1) ∧ ∀ i, ∃ u ∈ U, g.val i i = u}

variable (ι F) in
def unip : Set (GL ι F) := {g | (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1}

variable (ι) in
def framedFlagSchwartzFunctions (U : Subgroup Fˣ) : Set (GL ι F → Λ) := {f | IsLocallyConstant f ∧ (∀ g, ∀ n ∈ unip ι F, f (g * n) = f g) ∧
  (∀ g (t : ι → Fˣ), (∀ i, t i ∈ U) → f (g * diag t) = f g) ∧ ∃ C, IsCompact C ∧ Function.support f ⊆ C * unip ι F}

def integ (U : Subgroup Fˣ) : (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) →ₗ[Λ] GL ι F → Λ :=
  Finsupp.linearCombination Λ fun x g => if ∃ n ∈ unip ι F, ((g * n : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = x then 1 else 0

def tor (U : Subgroup Fˣ) (t : ι → Fˣ) : Module.End Λ (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) := hk Λ _ _ (diag t)
def weyl (U : Subgroup Fˣ) (w : Equiv.Perm ι) : Module.End Λ (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) := hk Λ _ _ (perm w⁻¹)
def down (U : Subgroup Fˣ) : (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) →ₗ[Λ] GL ι F ⧸ maxCompact ι F →₀ Λ := hk Λ _ _ 1
def up (U : Subgroup Fˣ) : (GL ι F ⧸ maxCompact ι F →₀ Λ) →ₗ[Λ] GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ := hk Λ _ _ 1
end ArtinAllFields.Loc
