import Gln.GaussianModel.ArthurParameters.Satake.Defs
import Mathlib.Algebra.Polynomial.Laurent

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Cartan Satake LaurentPolynomial
variable {ι M : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup M] [Module ℂ M]

variable (C) in
abbrev Hecke := C.AffWeyl →₀ ℤ[T;T⁻¹]

open Classical in
def rise (s : C.Node) (y : C.AffWeyl) : ℤ := if (y⁻¹ • s.aff).Pos then 1 else -1

def mulC (s : C.Node) : Module.End ℤ[T;T⁻¹] (Hecke C) :=
  Finsupp.linearCombination _ fun y => .single (s.refl * y) 1 + .single y (T (rise s y))

def kazhdanLusztigWordProduct : List C.Node → Hecke C
  | [] => .single 1 1
  | s :: u => mulC s (kazhdanLusztigWordProduct u)

def classOf : (List C.Node →₀ ℤ) →ₗ[ℤ] Hecke C := Finsupp.linearCombination ℤ kazhdanLusztigWordProduct

structure IsKazhdanLusztigElement (c : List C.Node →₀ ℤ) (w : C.AffWeyl) : Prop where
  parity : ∀ u ∈ c.support, u.length % 2 = w.length % 2
  lower (y n) : ((classOf c - .single w 1 : Hecke C) y).coeff n ≠ 0 → y.length < w.length ∧ 0 < n

structure IsTwisted (q : ℂ) (t : ∀ u : List C.Node, Mat u u → M) : Prop where
  add {u a b} : IsHom (H u) (H u) 0 a → IsHom (H u) (H u) 0 b → t u (a + b) = t u a + t u b
  cyclic {u u' i a b} : IsHom (H u) (H u') i a → IsHom (H u') (H u) (-i) b → t u' (a * b) = q ^ i • t u (b * a)

theorem _root_.ArthurParameters.Satake.IsCyclic.twisted {q : ℕ} {t : ∀ u : List C.Node, ℤ → Mat u u → M} (h : IsCyclic q t) : IsTwisted q (t · 0) :=
  ⟨fun a b => by simpa using h.linear 1 a b, fun a b => by simpa using h.cyclic a b⟩

def top (u : List C.Node) : Sub u := ⟨.replicate u.length true, by simp⟩

structure Simple (w : C.AffWeyl) where
  D : List C.Node
  x : Mat D D
  prod : (D.map Node.refl).prod = w
  length : D.length = w.length
  primitive : IsPrimitive x
  top : x (top D) (top D) = 1

structure Piece (S : ∀ w : C.AffWeyl, Simple w) (u : List C.Node) where
  w : C.AffWeyl
  d : ℤ
  a : Mat (S w).D u
  b : Mat u (S w).D
  hom_a : IsHom (H (S w).D) (H u) d a
  hom_b : IsHom (H u) (H (S w).D) (-d) b
  a_mul : a * (S w).x = a
  mul_b : (S w).x * b = b
  b_mul_a : b * a = (S w).x

end ArthurParameters.Soergel
