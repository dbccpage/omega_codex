import Gln.GaussianModel.ArthurParameters.Satake.EquivariantCohomology
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι I J I' J' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι}

@[ext] structure Obj (C : Cartan ι) (I : Type) where
  ep : I → C.AffWeyl
  L : ℤ → Submodule ℂ (I → Frac ι)
  left' {r v i j} : r ∈ forms ι i → v ∈ L j → r • v ∈ L (i + j)
  right' {r v i j} : r ∈ forms ι i → v ∈ L j → (fun x => ep x • r * v x) ∈ L (i + j)

def step (a : C.AffRoot) : Bool → C.AffWeyl
  | false => 1
  | true => a.refl

@[simp] theorem step_false (a : C.AffRoot) : step a false = 1 := rfl

@[simp] theorem step_true (a : C.AffRoot) : step a true = a.refl := rfl

namespace Obj
variable (M : Obj C I) (N : Obj C J) {r : Frac ι} {v v' : I → Frac ι} {i j d : ℤ}

variable {M} in
theorem congr (h : v ∈ M.L i) (f : ∀ x, v x = v' x) (e : i = d := by omega) : v' ∈ M.L d := e ▸ funext f ▸ h

theorem left (p : r ∈ forms ι i) (q : v ∈ M.L j) (e : i + j = d := by omega) : r • v ∈ M.L d := e ▸ M.left' p q

theorem right (p : r ∈ forms ι i) (q : v ∈ M.L j) (e : i + j = d := by omega) : (fun x => M.ep x • r * v x) ∈ M.L d := e ▸ M.right' p q

@[simps ep] def free (ep : I → C.AffWeyl) (deg : I → ℤ) : Obj C I where
  ep := ep
  L d := .pi .univ fun x => forms ι (d - deg x)
  left' p q x m := mul_mem_forms p (q x m)
  right' p q x m := mul_mem_forms (smul_mem_forms _ p) (q x m)

theorem mem_free {ep : I → C.AffWeyl} {deg} : v ∈ (free ep deg).L d ↔ ∀ x, v x ∈ forms ι (d - deg x) := by simp [free]

@[simps ep] def map (e : I ≃ J) : Obj C J where
  ep x := M.ep (e.symm x)
  L d := (M.L d).comap (LinearMap.funLeft ℂ _ e)
  left' := M.left'
  right' p q := Submodule.mem_comap.2 (congr (M.right' p q) (by simp))

theorem mem_map {e : I ≃ J} {v} : v ∈ (M.map e).L d ↔ (fun x => v (e x)) ∈ M.L d := .rfl

@[simps] def diff (a : C.AffRoot) : (Bool × I → Frac ι) →ₗ[ℂ] I → Frac ι where
  toFun v x := (v (false, x) - a.refl • v (true, x)) / root a
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [← smul_sub, smul_div_assoc]

@[simps ep] def cons (a : C.AffRoot) : Obj C (Bool × I) where
  ep x := step a x.1 * M.ep x.2
  L d := (M.L d).comap (LinearMap.funLeft ℂ _ (Prod.mk false)) ⊓ (M.L (d - 1)).comap (diff a)
  left' {r v i j} p q := ⟨M.left' p q.1, Submodule.mem_comap.2 <|
    congr (add_mem (M.left (d := i + j - 1) (diff_mem_forms a p) q.1) (M.left (smul_mem_forms a.refl p) q.2)) fun x => by simp; ring⟩
  right' p q := ⟨Submodule.mem_comap.2 (congr (M.right' p q.1) (by simp)), Submodule.mem_comap.2 (congr (M.right' p q.2) fun x => by simp [mul_smul]; ring)⟩

theorem mem_cons {a v} : v ∈ (M.cons a).L d ↔ (fun x => v (false, x)) ∈ M.L d ∧ diff a v ∈ M.L (d - 1) := .rfl

def pair (v : I → Frac ι) (v' : J → Frac ι) (x : I × J) : Frac ι := v x.1 * M.ep x.1 • v' x.2

@[simps ep] def tensor : Obj C (I × J) where
  ep x := M.ep x.1 * N.ep x.2
  L d := .span ℂ {f | ∃ i j, i + j = d ∧ ∃ v ∈ M.L i, ∃ v' ∈ N.L j, f = M.pair v v'}
  left' {r _ k _} p q := by
    refine (Submodule.span_le (p := .comap (DistribSMul.toLinearMap ℂ _ r) (.span ℂ _))).2 ?_ q
    rintro _ ⟨i, j, rfl, v, m, v', m', rfl⟩
    exact Submodule.subset_span ⟨_, j, by omega, _, M.left' p m, v', m', by ext; simp [pair, mul_assoc]⟩
  right' {r _ k _} p q := by
    refine (Submodule.span_le (p := .comap (LinearMap.mulLeft ℂ fun x : I × J => (M.ep x.1 * N.ep x.2) • r) (.span ℂ _))).2 ?_ q
    rintro _ ⟨i, j, rfl, v, m, v', m', rfl⟩
    exact Submodule.subset_span ⟨i, k + j, by omega, v, m, _, N.right' p m', by ext; simp [pair, mul_smul, mul_left_comm]⟩

end Obj

structure IsHom [Fintype I] (M : Obj C I) (N : Obj C J) (d : ℤ) (A : Matrix J I (Frac ι)) : Prop where
  ep (y x) : A y x ≠ 0 → N.ep y = M.ep x
  maps {i v} : v ∈ M.L i → A *ᵥ v ∈ N.L (i + d)

def Obj.kron (M : Obj C I) (A : Matrix I' I (Frac ι)) (B : Matrix J' J (Frac ι)) : Matrix (I' × J') (I × J) (Frac ι) :=
  of fun y x => A y.1 x.1 * M.ep x.1 • B y.2 x.2

@[ext] structure Sub (w : List C.Node) where
  moves : List Bool
  length_eq : moves.length = w.length

namespace Sub
variable {s : C.Node} {u w : List C.Node}
attribute [simp] length_eq

instance instDecidableEq : DecidableEq (Sub w) := fun _ _ => decidable_of_iff _ Sub.ext_iff.symm

instance instFintype : Fintype (Sub w) := .ofEquiv (List.Vector Bool w.length) ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Unique (Sub ([] : List C.Node)) := ⟨⟨[], rfl⟩, fun x => Sub.ext (List.eq_nil_of_length_eq_zero x.2)⟩

def cons : Bool × Sub w ≃ Sub (s :: w) where
  toFun x := ⟨x.1 :: x.2.1, by simp⟩
  invFun x := (x.1.headD false, ⟨x.1.tail, by simp⟩)
  right_inv := by rintro ⟨_ | _, h⟩; exacts [by simp at h, rfl]

def append : Sub u × Sub w ≃ Sub (u ++ w) where
  toFun x := ⟨x.1.1 ++ x.2.1, by simp⟩
  invFun x := (⟨x.1.take u.length, by simp⟩, ⟨x.1.drop u.length, by simp⟩)
  left_inv x := by simp [List.take_left', List.drop_left']
  right_inv x := by simp

def reverse : Sub w ≃ Sub w.reverse where
  toFun x := ⟨x.1.reverse, by simp⟩
  invFun x := ⟨x.1.reverse, by simp⟩
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem moves_cons (x : Bool × Sub w) : (cons (s := s) x).1 = x.1 :: x.2.1 := rfl

@[simp] theorem moves_append (x : Sub u × Sub w) : (append x).1 = x.1.1 ++ x.2.1 := rfl

@[simp] theorem moves_reverse (x : Sub w) : (reverse x).1 = x.1.reverse := rfl

variable (w) in
def of (l : List Bool) : Sub w := ⟨l.takeD w.length false, by simp⟩

end Sub

def walkOf (a : C.Node → C.AffRoot) : List C.Node → List Bool → C.AffWeyl
  | s :: w, b :: l => step (a s) b * walkOf a w l
  | _, _ => 1

def wordOf (a : C.Node → C.AffRoot) : ∀ w : List C.Node, Obj C (Sub w)
  | [] => .free 1 0
  | s :: w => ((wordOf a w).cons (a s)).map Sub.cons

abbrev walk : List C.Node → List Bool → C.AffWeyl := walkOf Node.aff

abbrev H (w : List C.Node) : Obj C (Sub w) := wordOf Node.aff w

theorem wordOf_endpoint (a) : ∀ (w : List C.Node) (x), (wordOf a w).ep x = walkOf a w x.1
  | [], _ => by simp [wordOf, walkOf]
  | _ :: w, x => by obtain ⟨x, rfl⟩ := Sub.cons.surjective x; simp [wordOf, walkOf, wordOf_endpoint a w]

abbrev Mat (u u' : List C.Node) := Matrix (Sub u') (Sub u) (Frac ι)

def walls : List C.Node → List Bool → Frac ι
  | s :: w, b :: l => root s.aff * step s.aff b • walls w l
  | _, _ => 1

def sign (l : List Bool) : ℤ := (-1) ^ l.count true

def euler (w : List C.Node) (l : List Bool) : Frac ι := sign l * walls w l

variable {u u' : List C.Node}

def flip (A : Mat u u') : Mat u' u := .of fun x y => A y x * walls u x.1 / walls u' y.1

def dual (A : Mat u u') : Mat u'.reverse u.reverse :=
  .of fun x y => walk u.reverse x.1 • flip A (Sub.reverse.symm x) (Sub.reverse.symm y)

def correspondenceCycle (A : Mat u u') (w : List C.Node) (x : Sub w) : Frac ι := A (.of u' x.1) (.of u x.1.reverse) * walls u (Sub.of u x.1.reverse).1

end ArthurParameters.Satake
