import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
namespace ArtinAllFields.Zeta
open Ch
variable (A : Type) [CommRing A] (q : ℕ)

abbrev Cyc : Type := MonoidAlgebra A (Multiplicative (ZMod q))

def Cyc.aug : Cyc A q →ₐ[A] A := MonoidAlgebra.lift A A _ 1

def per (k : ℕ) : Cyc A q := (MonoidAlgebra.of A _ (.ofAdd 1) - 1) ^ if Even k then 1 else q - 1

@[nolint unusedArguments] def Fix (M : Type) [AddCommGroup M] [Module (Cyc A q) M] : Type := ℕ → M

variable {A q} {M M' T : Type} [AddCommGroup M] [Module (Cyc A q) M] [AddCommGroup M'] [Module (Cyc A q) M'] [AddCommGroup T] [Module A T]

instance : AddCommGroup (Fix A q M) := inferInstanceAs (AddCommGroup (ℕ → M))
instance : Module A (Fix A q M) := Module.compHom (ℕ → M) (algebraMap A (Cyc A q))

def Fix.of (x : M) : Fix A q M := fun k => if k = 0 then x else 0

def Fix.map (f : M →ₗ[Cyc A q] M') : Fix A q M →ₗ[A] Fix A q M' where
  toFun y k := f (y k)
  map_add' _ _ := funext fun _ => f.map_add _ _
  map_smul' a y := funext fun k => f.map_smul (algebraMap A (Cyc A q) a) (y k)

variable [DifferentialGrading M] [DifferentialGrading T]

instance : DifferentialGrading (Fix A q M) where
  d := AddMonoidHom.mk' (M := ℕ → M) (G := ℕ → M) (fun y k => (-1 : ℤ) ^ k • d (y k) + (if k = 0 then 0 else per A q (k - 1)) • y (k - 1))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, map_add, smul_add]; abel
  X n := AddSubgroup.pi .univ fun k : ℕ => DifferentialGrading.X (M := M) (n + k)

variable (A q) (red : M → T)

structure IsRed : Prop where
  up : IsDifferentialGraded (Cyc A q) M
  down : IsDifferentialGraded A T
  proj : Module.Projective (Cyc A q) M
  add : ∀ x y, red (x + y) = red x + red y
  smul : ∀ (a : Cyc A q) x, red (a • x) = Cyc.aug A q a • red x
  hom : IsHom 0 red
  surj : Function.Surjective red
  ker : ∀ x, red x = 0 → ∃ y, x = per A q 0 • y

def norm (x : T) : Fix A q M := .of (per A q 1 • Function.invFun red x)

def IsIteratedBockstein (k : ℕ) (κ : T → T) : Prop := ∃ σ : ℕ → T →ₛₗ[algebraMap A (Cyc A q)] M, (∀ i : ℕ, Deg (-i) (σ i)) ∧ red ∘ σ 0 = id ∧ red ∘ σ k = κ ∧
  ∀ (i n : ℕ), ∀ x ∈ DifferentialGrading.X (M := T) n, d (σ i x) - σ i (d x) = (-1 : ℤ) ^ n • per A q i • σ (i + 1) x

end ArtinAllFields.Zeta
