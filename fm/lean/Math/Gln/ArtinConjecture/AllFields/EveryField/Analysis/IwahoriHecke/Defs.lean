import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] (K : PField p) (N : ℕ)

def iwahoriSubgroup₈ : Subgroup (GL (Fin N) K) := .closure {x | x ∈ Vec.cpt K N ∧ ∀ i j, j < i → ‖x i j‖ < 1}

def lev (h : ℕ) : Subgroup (GL (Fin N) K) := .closure {x | ∀ i j, ‖(x.val - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1)}

def intg : Submonoid (GL (Fin N) K) := .closure {x | ∀ i j, ‖x i j‖ ≤ 1}

def mon [NeZero N] : Submonoid (GL (Fin N) K) :=
  .closure {x | ‖x 0 0‖ ≤ 1 ∧ (∀ i j, ‖x i j‖ ≤ ‖x 0 0‖) ∧ ∀ i ≠ 0, ‖x i 0‖ < ‖x 0 0‖}

variable {K}

structure IsUnif (ϖ : Kˣ) (q : ℕ) : Prop where
  lt : ∀ x : K, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(ϖ : K)‖
  card : q * ‖(ϖ : K)‖ ^ Module.finrank ℚ_[p] K = 1

def dg (j : ℕ) (z : Kˣ) : GL (Fin N) K :=
  Units.map (Matrix.diagonalRingHom (Fin N) K).toMonoidHom (MulEquiv.piUnits.symm fun i => if i.1 < j then 1 else z)

variable (K) in
abbrev IwahoriModuleEnd : Type := Module.End ℤ (GL (Fin N) K ⧸ iwahoriSubgroup₈ K N →₀ ℤ)

variable {N} {M : Type} [AddCommGroup M]

structure IsAct (Δ : Submonoid (GL (Fin N) K)) (A : GL (Fin N) K → M → M) : Prop where
  le : (iwahoriSubgroup₈ K N).toSubmonoid ≤ Δ
  add : ∀ x a b, A x (a + b) = A x a + A x b
  one : ∀ m, A 1 m = m
  mul : ∀ x ∈ Δ, ∀ y ∈ Δ, ∀ m, A (x * y) m = A y (A x m)

def onFun (A : GL (Fin N) K → M → M) (x : GL (Fin N) K) (φ : GL (Fin N) K → M) (a : GL (Fin N) K) : M := A x (φ (a * x⁻¹))

namespace IwahoriModuleEnd

def T (t : GL (Fin N) K) : IwahoriModuleEnd K N := Finsupp.linearCombination ℤ fun c =>
  ∑ᶠ r ∈ MulAction.orbit (iwahoriSubgroup₈ K N) ((t⁻¹ : GL (Fin N) K) : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N), Finsupp.single (c.out • r) 1

def ring (Δ : Submonoid (GL (Fin N) K)) : Subring (IwahoriModuleEnd K N) := .closure (T '' Δ)

def op (h : IwahoriModuleEnd K N) (A : GL (Fin N) K → M → M) (m : M) : M :=
  (h (.single ((1 : GL (Fin N) K) : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N) 1)).sum fun c n => n • A c.out⁻¹ m

variable (N) in
def U (ϖ : Kˣ) (j : ℕ) : IwahoriModuleEnd K N := T (dg N j ϖ)

def X (ϖ : Kˣ) (q : ℕ) (i : Fin N) : IwahoriModuleEnd K N :=
  Classical.epsilon fun x => x ∈ ring ⊤ ∧ x * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i

end IwahoriModuleEnd
end ArtinAllFields.EF.An
