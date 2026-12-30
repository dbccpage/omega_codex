import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

namespace ArthurParameters.Spectator.Order

open RamanujanBound Variety Function

noncomputable section

variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {r : ℕ} {i j d : ℤ}

variable (k) in
def var (i : Fin (r + 1)) : (base k r).A := MvPolynomial.X i

theorem var_mem (i : Fin (r + 1)) : var k i ∈ (base k r).deg (1 : ℤ) := MvPolynomial.isWeightedHomogeneous_X ..

theorem var_induction {C : (base k r).A → Prop} (const : ∀ c : k, C (algebraMap _ _ c)) (add : ∀ a b, C a → C b → C (a + b))
    (mul : ∀ a i, C a → C (a * var k i)) (a) : C a := MvPolynomial.induction_on (motive := C) a const add mul

structure IsRees (M : (base k r).Mod) (F : ℤ → Submodule k V) (t : Fin (r + 1) → V → V) where
  hom : M →ₗ[k] V
  bijOn (j : ℤ) : Set.BijOn hom (M.deg j) (F j)
  smul (i : Fin (r + 1)) (m : M) : hom (var k i • m) = t i (hom m)

section

variable (F : ℤ → Submodule k V) (F' : ℤ → Submodule k V')

abbrev Total : Type := DirectSum ℤ fun j => F j

abbrev of (j : ℤ) : F j →ₗ[k] Total F := DirectSum.lof k ℤ (fun j => F j) j

def total : Total F →ₗ[k] V := DirectSum.toModule k _ _ fun j => (F j).subtype

@[simp] theorem total_of (x : F j) : total F (of F j x) = x := DirectSum.toModule_lof ..

theorem bijOn_total (j : ℤ) : Set.BijOn (total F) (of F j).range (F j) :=
  ⟨by rintro _ ⟨x, rfl⟩; simp, by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; simp +contextual, fun x h => ⟨_, ⟨⟨x, h⟩, rfl⟩, by simp⟩⟩

def shift (f : V →ₗ[k] V') (d : ℤ) (h : ∀ j, ∀ x ∈ F j, f x ∈ F' (j + d)) : Total F →ₗ[k] Total F' :=
  DirectSum.toModule k _ _ fun j => of F' _ ∘ₗ f.restrict (h j)

@[simp] theorem shift_of (f h) (x : F j) : shift F F' f d h (of F j x) = of F' (j + d) ⟨f x, h j x x.2⟩ := DirectSum.toModule_lof ..

variable {F}

theorem of_eq {x : F i} {y : F j} (e : i = j) (h : x.1 = y.1) : of F i x = of F j y := by subst e; rw [Subtype.ext h]

@[elab_as_elim] theorem induction {C : Total F → Prop} (x : Total F) (of : ∀ j x, C (of F j x)) (add : ∀ x y, C x → C y → C (x + y)) : C x :=
  DirectSum.induction_on x (by simpa using of 0 0) of add

end

variable (k r) in
structure FAlg where
  A : Type
  [ring : Ring A]
  [algebra : Algebra k A]
  F : ℤ → Submodule k A
  [graded : SetLike.GradedMonoid F]
  t : Fin (r + 1) → A
  mem (i : Fin (r + 1)) : t i ∈ F 1
  comm (i : Fin (r + 1)) (x : A) : x * t i = t i * x

attribute [instance] FAlg.ring FAlg.algebra FAlg.graded

namespace FAlg

variable (𝒜 : FAlg k r)

theorem of_mul (x : 𝒜.F i) (y : 𝒜.F j) : of 𝒜.F i x * of 𝒜.F j y = of 𝒜.F (i + j) ⟨x * y, SetLike.mul_mem_graded x.2 y.2⟩ := DirectSum.of_mul_of ..

instance : GradedAlgebra fun j => (of 𝒜.F j).range where
  one_mem := ⟨⟨1, SetLike.one_mem_graded _⟩, rfl⟩
  mul_mem := by rintro i j _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (𝒜.of_mul x y).symm⟩
  __ := (isInternal_range_lof _).chooseDecomposition

def poly : MvPolynomial (Fin (r + 1)) k →ₐ[k] Subalgebra.center k (Total 𝒜.F) := MvPolynomial.aeval fun i => ⟨of 𝒜.F 1 ⟨_, 𝒜.mem i⟩,
  Subalgebra.mem_center_iff.2 fun x => induction x (fun j x => by rw [of_mul, of_mul]; exact of_eq (add_comm ..) (𝒜.comm ..))
    fun _ _ a b => by rw [add_mul, mul_add, a, b]⟩

theorem poly_X (i) : (𝒜.poly (.X i)).1 = of 𝒜.F 1 ⟨_, 𝒜.mem i⟩ := by simp [poly]

theorem poly_mem {a : MvPolynomial (Fin (r + 1)) k} (h : a.IsWeightedHomogeneous (fun _ => (1 : ℤ)) j) : (𝒜.poly a).1 ∈ (of 𝒜.F j).range := by
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | monomial m c e =>
    subst e
    induction m using Finsupp.induction with
    | zero => rw [map_zero]; simpa [-LinearMap.mem_range] using SetLike.algebraMap_mem_graded (fun j => (of 𝒜.F j).range) c
    | single_add i n m _ _ ih =>
      rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
      exact SetLike.mul_mem_graded (A := fun j => (of 𝒜.F j).range) (SetLike.pow_mem_graded (A := fun j => (of 𝒜.F j).range) n ⟨_, (𝒜.poly_X i).symm⟩) ih

def alg : (base k r).Alg :=
  let f : (base k r).A →ₐ[k] Total 𝒜.F := (Subalgebra.val _).comp 𝒜.poly
  letI := f.toAlgebra' fun a x => (Subalgebra.mem_center_iff.1 (𝒜.poly a).2 x).symm
  { B := Total 𝒜.F
    tower := .of_algebraMap_eq fun c => (f.commutes c).symm
    deg := fun j : ℤ => (of 𝒜.F j).range
    graded := (inferInstance : GradedAlgebra fun j : ℤ => (of 𝒜.F j).range)
    algebraMap_mem := fun h => 𝒜.poly_mem h }

def val : 𝒜.alg.B →ₐ[k] 𝒜.A := DirectSum.coeAlgHom 𝒜.F

theorem bijOn (j : ℤ) : Set.BijOn 𝒜.val (𝒜.alg.deg j) (𝒜.F j) := bijOn_total 𝒜.F j

@[simp] theorem val_coord (i) : 𝒜.val (coord 𝒜.alg i) = 𝒜.t i := (congrArg (total 𝒜.F) (𝒜.poly_X i)).trans (total_of ..)

theorem coord_mem (i) : coord 𝒜.alg i ∈ 𝒜.alg.deg (1 : ℤ) := 𝒜.alg.algebraMap_mem (var_mem i)

theorem mul_mem {x y} (a : x ∈ 𝒜.alg.deg i) (b : y ∈ 𝒜.alg.deg j) : x * y ∈ 𝒜.alg.deg (i + j) := SetLike.mul_mem_graded (ι := (base k r).G) a b

def isRees : IsRees 𝒜.alg.mod 𝒜.F (𝒜.t · * ·) :=
  ⟨𝒜.val.toLinearMap, 𝒜.bijOn, fun i m => by rw [Algebra.smul_def, ← val_coord]; exact map_mul 𝒜.val ..⟩

end FAlg

structure Action (𝒜 : FAlg k r) (F : ℤ → Submodule k V) where
  ρ : 𝒜.A →ₐ[k] Module.End k V
  mem {i : ℤ} {a} : a ∈ 𝒜.F i → ∀ j, ∀ x ∈ F j, ρ a x ∈ F (j + i)

namespace Action

variable {𝒜 ℬ : FAlg k r} {F : ℤ → Submodule k V} {F' : ℤ → Submodule k V'} (M : Action 𝒜 F)

def part (i : ℤ) : 𝒜.F i →ₗ[k] Module.End k (Total F) where
  toFun a := shift F F (M.ρ a) i (M.mem a.2)
  map_add' a b := DirectSum.linearMap_ext _ fun j => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, shift_of, ← map_add (of F _)]
    exact of_eq rfl (by simp)
  map_smul' c a := DirectSum.linearMap_ext _ fun j => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, shift_of, ← map_smul (of F _)]
    exact of_eq rfl (by simp)

theorem exists_act : ∃ f : Total 𝒜.F →ₐ[k] Module.End k (Total F), ∀ i a, f (of 𝒜.F i a) = M.part i a := by
  have (B : Type) [Semiring B] [Algebra k B] (f : ∀ i, 𝒜.F i →ₗ[k] B) (a b i x) : DirectSum.toAlgebra k (fun i => 𝒜.F i) f a b (of 𝒜.F i x) = f i x :=
    DirectSum.toAddMonoid_of (fun i => (f i).toAddMonoidHom) i x
  refine ⟨_, this _ M.part ?_ fun a b => ?_⟩ <;> refine DirectSum.linearMap_ext _ fun j => LinearMap.ext fun x => ?_
  all_goals simp only [part, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Module.End.one_apply, shift_of]
  all_goals exact of_eq (by omega) (by simp)

def act : Total 𝒜.F →ₐ[k] Module.End k (Total F) := M.exists_act.choose

theorem act_of (a : 𝒜.F i) : M.act (of 𝒜.F i a) = shift F F (M.ρ a) i (M.mem a.2) := M.exists_act.choose_spec i a

def mod : (base k r).Mod :=
  letI := Module.compHom (Total F) (M.act.toRingHom.comp (algebraMap (base k r).A 𝒜.alg.B))
  { carrier := Total F
    tower := .of_algebraMap_smul fun c x => LinearMap.congr_fun ((M.act.comp (IsScalarTower.toAlgHom k (base k r).A 𝒜.alg.B)).commutes c) x
    deg := fun j : ℤ => (of F j).range
    internal := isInternal_range_lof (G := ℤ) _
    smul_mem := by
      rintro i j a _ h ⟨x, rfl⟩
      obtain ⟨b, e⟩ := 𝒜.alg.algebraMap_mem h
      exact ⟨⟨M.ρ b x, Int.add_comm j i ▸ M.mem b.2 j x x.2⟩, .trans (by rw [act_of, shift_of]; exact of_eq (Int.add_comm i j) rfl) congr(M.act $e (of F j x))⟩ }

def op (N : Action ℬ F) : ℬ.alg.B →ₐ[k] Module.End k M.mod := N.act

instance : Module 𝒜.alg.B M.mod := .compHom _ (M.op M).toRingHom

instance : IsScalarTower (base k r).A 𝒜.alg.B M.mod := .of_algebraMap_smul fun _ _ => rfl

def val : M.mod →ₗ[k] V := total F

theorem bijOn (j : ℤ) : Set.BijOn M.val (M.mod.deg j) (F j) := bijOn_total F j

@[simp] theorem val_op (N : Action ℬ F) (a x) : M.val (M.op N a x) = N.ρ (ℬ.val a) (M.val x) := by
  change total F (N.act a x) = N.ρ (total ℬ.F a) (total F x)
  revert a x
  exact fun (a : Total ℬ.F) (x : Total F) => induction a (fun _ _ => induction x (by simp [act_of]) (by simp +contextual)) (by simp +contextual)

@[simp] theorem val_smul (a : 𝒜.alg.B) (x) : M.val (a • x) = M.ρ (𝒜.val a) (M.val x) := M.val_op M a x

theorem op_mem (N : Action ℬ F) {a x} : a ∈ ℬ.alg.deg i → x ∈ M.mod.deg j → M.op N a x ∈ M.mod.deg (i + j) := by
  rintro ⟨a, rfl⟩ ⟨x, rfl⟩
  change N.act (of _ i a) (of F j x) ∈ (of F (i + j)).range
  rw [add_comm, act_of, shift_of]
  exact ⟨_, rfl⟩

def isRees : IsRees M.mod F fun i => M.ρ (𝒜.t i) := ⟨M.val, M.bijOn, fun i m => 𝒜.val_coord i ▸ M.val_smul _ m⟩

theorem ext (j : ℤ) {x y} (hx : x ∈ M.mod.deg j) (hy : y ∈ M.mod.deg i) (e : i = j) (h : M.val x = M.val y) : x = y := (M.bijOn j).injOn hx (e ▸ hy) h

theorem exists_map (N : Action 𝒜 F') (f : V →ₗ[k] V') (d : ℤ) (h : ∀ j, ∀ x ∈ F j, f x ∈ F' (j + d)) (e : ∀ a j, ∀ x ∈ F j, f (M.ρ a x) = N.ρ a (f x)) :
    ∃ u : M.mod →ₗ[𝒜.alg.B] N.mod, (∀ {j : ℤ} {x}, x ∈ M.mod.deg j → u x ∈ N.mod.deg (j + d)) ∧ ∀ x, N.val (u x) = f (M.val x) := by
  obtain ⟨u, mem, val⟩ : ∃ u : M.mod →ₗ[k] N.mod, (∀ {j : ℤ} {x}, x ∈ M.mod.deg j → u x ∈ N.mod.deg (j + d)) ∧ ∀ x, N.val (u x) = f (M.val x) :=
    ⟨shift F F' f d h, by rintro j _ ⟨x, rfl⟩; exact ⟨_, (shift_of F F' f h x).symm⟩,
      fun x : Total F => show total F' (shift F F' f d h x) = f (total F x) from induction x (by simp) (by simp +contextual)⟩
  refine ⟨⟨u, fun a x => ?_⟩, mem, val⟩
  change u (a • x) = a • u x
  refine 𝒜.alg.mod.induction (fun (i : ℤ) a ha => M.mod.induction (fun (j : ℤ) x hx => ?_) (by simp +contextual) x) (by simp +contextual [add_smul]) a
  exact N.ext _ (mem (M.op_mem M ha hx)) (N.op_mem N ha (mem hx)) (by omega) (by simp [val, e _ j _ ((M.bijOn j).1 hx)])

end Action

end

end ArthurParameters.Spectator.Order
