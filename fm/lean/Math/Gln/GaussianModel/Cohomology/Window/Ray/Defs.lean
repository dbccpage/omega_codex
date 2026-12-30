import Gln.GaussianModel.Cohomology.Window.Defs
import Gln.GaussianModel.Cohomology.Window.Exactness
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.Idempotents

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct Finset
variable {k : Type} [Field k] {X Y : Variety k} {Λ B B' σ : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

variable (X B) in
structure Chart where
  idx : Type
  deg : idx → X.G
  e : idx → B
  Arrow : idx → idx → Type
  form {i j} : Arrow i j → X.A
  op {i j} : Arrow i j → B

abbrev Chart.prod (c : Chart X B) (c' : Chart Y B') : Chart (X.prod Y) (B ⊗[k] B') where
  idx := c.idx × c'.idx
  deg i := (c.deg i.1, c'.deg i.2)
  e i := c.e i.1 ⊗ₜ c'.e i.2
  Arrow i j := c.Arrow i.1 j.1 × c'.Arrow i.2 j.2
  form p := c.form p.1 ⊗ₜ c'.form p.2
  op p := c.op p.1 ⊗ₜ c'.op p.2

structure Chart.Restricts (c : Chart X B) (M : X.Rep Λ) (V : WindowAlgebraModule k Λ B) (f : ∀ i, M.Part (c.deg i) →ₗ[Λ] V) : Prop where
  inj (i) : Injective (f i)
  range (i) : (f i).range = (V.act (c.e i)).range
  act {i j} (p : c.Arrow i j) (m m') : m'.val = c.form p • m.val → V.act (c.op p) (f i m) = f j m'

structure Ray (S : X.System σ) (n : ℕ) (B : Type) [Ring B] [Algebra k B] where
  e : ℤ → B
  x : MvPolynomial σ k →ₐ[k] B
  ortho : OrthogonalIdempotents e
  sum_e : ∑ i ∈ Ioc 0 (n : ℤ), e i = 1
  e_x (i s) : e i * x (.X s) = x (.X s) * e (i + 1)
  eqn {p : MvPolynomial σ k} {j : ℕ} : p.IsHomogeneous (j + 1) → p.aeval S.val = 0 → x p = 0

namespace Ray
variable {S : X.System σ} {n : ℕ} (r : Ray S n B)

def eval : FreeAlgebra k (ℤ ⊕ MvPolynomial σ k) →ₐ[k] B := FreeAlgebra.lift k (Sum.elim r.e r.x)

variable (S n)

def Rel (a b : FreeAlgebra k (ℤ ⊕ MvPolynomial σ k)) : Prop := ∀ (B : Type) [Ring B] [Algebra k B] (r : Ray S n B), r.eval a = r.eval b

def Alg : Type := RingQuot (Rel S n)

instance : Ring (Alg S n) := inferInstanceAs (Ring (RingQuot _))
instance : Algebra k (Alg S n) := inferInstanceAs (Algebra k (RingQuot _))

def mk' : FreeAlgebra k (ℤ ⊕ MvPolynomial σ k) →ₐ[k] Alg S n := RingQuot.mkAlgHom k _

def univ : Ray S n (Alg S n) :=
  have E {a b} (h : Rel S n a b) : mk' S n a = mk' S n b := RingQuot.mkAlgHom_rel k h
  { e i := mk' S n (.ι k (.inl i))
    x := .ofLinearMap ⟨⟨fun p => mk' S n (.ι k (.inr p)), fun _ _ => (E (by simp [Rel, eval])).trans (map_add ..)⟩,
      fun _ _ => (E (by simp [Rel, eval])).trans (map_smul ..)⟩ ((E (by simp [Rel, eval])).trans (map_one _)) fun _ _ => (E (by simp [Rel, eval])).trans (map_mul ..)
    ortho := ⟨fun i => (map_mul ..).symm.trans (E fun _ _ _ r => by simpa [eval] using (r.ortho.idem i).eq),
      fun _ _ h => (map_mul ..).symm.trans ((E fun _ _ _ r => by simpa [eval] using r.ortho.ortho h).trans (map_zero _))⟩
    sum_e := (map_sum ..).symm.trans ((E (by simp [Rel, eval, sum_e])).trans (map_one _))
    e_x _ _ := (map_mul ..).symm.trans ((E (by simp [Rel, eval, e_x])).trans (map_mul ..))
    eqn h z := (E fun _ _ _ r => by simpa [eval] using r.eqn h z).trans (map_zero _) }

variable {S n}

def lift : Alg S n →ₐ[k] B := RingQuot.liftAlgHom k ⟨r.eval, fun _ _ h => h B r⟩

theorem lift_mk (a) : r.lift (mk' S n a) = r.eval a := RingQuot.liftAlgHom_mkAlgHom_apply ..
@[simp] theorem lift_e (i) : r.lift ((univ S n).e i) = r.e i := (r.lift_mk _).trans (by simp [eval])
@[simp] theorem lift_x (p) : r.lift ((univ S n).x p) = r.x p := (r.lift_mk _).trans (by simp [eval])

@[elab_as_elim] theorem induction {P : Alg S n → Prop} (b) (e : ∀ i, P ((univ S n).e i)) (x : ∀ p, P ((univ S n).x p)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) : P b := by
  obtain ⟨b, rfl⟩ : ∃ a, mk' S n a = b := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction with
  | grade0 c => simpa using x (algebraMap k _ c)
  | grade1 i => exact i.rec e x
  | mul a b p q => rw [map_mul]; exact mul _ _ p q
  | add a b p q => rw [map_add]; exact add _ _ p q

attribute [irreducible] univ lift

abbrev toMod {V : Type} [AddCommGroup V] [Module Λ V] [Module k V] [IsScalarTower k Λ V] (r : Ray S n (Module.End Λ V)ᵐᵒᵖ) : WindowAlgebraModule k Λ (Alg S n) where
  carrier := V
  act := (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ r.lift.toLinearMap
  act_one := by simp
  act_mul := by simp

variable (S n)

abbrev chart : Chart X (Alg S n) where
  idx := Set.Ioc 0 (n : ℤ)
  deg i := i.1 • S.deg
  e i := (univ S n).e i
  Arrow i j := {p : MvPolynomial σ k // ∃ d : ℕ, p.IsHomogeneous d ∧ i.1 + d = j}
  form p := p.1.aeval S.val
  op p := (univ S n).x p

variable {S n} in
def Koszul [LinearOrder σ] (V : WindowAlgebraModule k Λ (Alg S n)) (g : ℤ) : Prop :=
  Strand (fun s => (V.act ((univ S n).x (.X s))).toAddMonoidHom) fun T => (V.act ((univ S n).e (g + #T))).range.toAddSubgroup

end Ray
end GaussianCohomology.Window
