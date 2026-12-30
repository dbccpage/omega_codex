import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.DependsOn

noncomputable section
namespace FiniteCoverTheory.Entropy
open scoped BigOperators

variable {Ω α β κ : Type*} [Fintype Ω]

open Classical in
def pr (E : Ω → Prop) : ℝ := 𝔼 x, if E x then 1 else 0

def ent (k : Ω → α) : ℝ := 𝔼 x, -Real.logb 2 (pr (k · = k x))

def given (k : Ω → α) (k' : Ω → β) : ℝ := ent (fun x => (k x, k' x)) - ent k'

def info (k : Ω → α) (k' : Ω → β) : ℝ := ent k - given k k'

def gap (k : Ω → α) (k' : Ω → β) : ℝ := given k k' + given k' k

structure Lens (Ω A : Type*) where
  get : Ω → A
  set : A → Ω → Ω
  get_set (a x) : get (set a x) = a
  set_get (x) : set (get x) x = x
  set_set (a b x) : set a (set b x) = set a x

namespace Lens
variable {Ω Ω' A B : Type*}
attribute [simp] get_set set_get set_set

def rest (l : Lens Ω A) (x : Ω) : A → Ω := fun a => l.set a x

@[simps] def ofEquiv (e : Ω ≃ A) : Lens Ω A := ⟨e, fun a _ => e.symm a, by simp, by simp, by simp⟩
@[simps!] def id : Lens A A := ofEquiv (.refl A)
@[simps] def fst : Lens (A × B) A := ⟨Prod.fst, fun a x => (a, x.2), by simp, by simp, by simp⟩
@[simps] def snd : Lens (A × B) B := ⟨Prod.snd, fun b x => (x.1, b), by simp, by simp, by simp⟩
@[simps] def apply {ι : Type*} [DecidableEq ι] {A : ι → Type*} (i : ι) : Lens (∀ i, A i) (A i) :=
  ⟨fun x => x i, fun a x => Function.update x i a, by simp, by simp, by simp⟩
@[simps] def trans (l : Lens Ω A) (m : Lens A B) : Lens Ω B :=
  ⟨fun x => m.get (l.get x), fun b x => l.set (m.set b (l.get x)) x, by simp, by simp, by simp⟩
@[simps] def prod (l : Lens Ω A) (m : Lens Ω' B) : Lens (Ω × Ω') (A × B) :=
  ⟨fun x => (l.get x.1, m.get x.2), fun a x => (l.set a.1 x.1, m.set a.2 x.2), by simp, by simp, by simp⟩

def perm (l : Lens Ω A) : Equiv.Perm A →* Equiv.Perm Ω :=
  .mk' (fun γ => ⟨fun x => l.set (γ (l.get x)) x, fun x => l.set (γ.symm (l.get x)) x, fun _ => by simp, fun _ => by simp⟩) fun _ _ => by ext; simp

@[simp] theorem perm_apply (l : Lens Ω A) (γ x) : l.perm γ x = l.set (γ (l.get x)) x := rfl
@[simp] theorem perm_symm_apply (l : Lens Ω A) (γ x) : (l.perm γ).symm x = l.set (γ.symm (l.get x)) x := rfl
@[simp] theorem rest_set (l : Lens Ω A) (a x) : l.rest (l.set a x) = l.rest x := by ext; simp [rest]

theorem rest_eq_iff (l : Lens Ω A) {x y} : l.rest x = l.rest y ↔ l.set (l.get y) x = y :=
  ⟨fun h => (congrFun h _).trans (l.set_get y), fun h => by rw [← h, rest_set]⟩

theorem eq_iff (l : Lens Ω A) {x y} : x = y ↔ l.get x = l.get y ∧ l.rest x = l.rest y :=
  ⟨by simp +contextual, fun ⟨a, b⟩ => by rwa [rest_eq_iff, ← a, set_get] at b⟩

@[simp] theorem rest_fst_eq_iff {x y : A × B} : fst.rest x = fst.rest y ↔ x.2 = y.2 := by simp [rest_eq_iff, Prod.ext_iff]
@[simp] theorem rest_snd_eq_iff {x y : A × B} : snd.rest x = snd.rest y ↔ x.1 = y.1 := by simp [rest_eq_iff, Prod.ext_iff]
theorem perm_trans (l : Lens Ω A) (m : Lens A B) (γ) : (l.trans m).perm γ = l.perm (m.perm γ) := rfl

end Lens
end FiniteCoverTheory.Entropy
