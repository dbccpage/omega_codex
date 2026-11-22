import CoreSoundness
import Owe200.ForkDependentProduct

namespace Owe200.CoreModel.ForkAbstraction

open Owe200.ForkPi

universe u v w z

/-- A one-world interpretation only sees members of its domain at that world. -/
private theorem presented_constant {D : Type u} (M : Operations D) (d : D) :
    Presented M (fun _ => d) := ⟨.param d, trivial, fun _ => rfl⟩

theorem constants_on_empty {D : Type u} {M : Operations D} (laws : Laws M) (A p q : D)
    (empty : ∀ x, ¬ M.mem x A) : M.lam A (fun _ => p) = M.lam A (fun _ => q) :=
  laws.lam_congr (presented_constant M p) (presented_constant M q)
    (fun x h => (empty x h).elim)

theorem function_from_empty {D : Type u} {M : Operations D} (laws : Laws M) (A B : D)
    (empty : ∀ x, ¬ M.mem x A) : ∃ f, M.mem f (M.pi A (fun _ => B)) :=
  ⟨M.lam A (fun _ => B), laws.intro (j := 0) (presented_constant M B) (presented_constant M B)
    (fun x h => (empty x h).elim) (fun x h => (empty x h).elim)⟩

def terminal : Ctx := ⟨Unit, fun _ => Unit, fun _ _ => ()⟩
def arguments : Ty terminal := ⟨fun _ => Empty, fun _ _ => Unit, fun _ _ x => nomatch x⟩
def booleanResults : Fam arguments := ⟨fun _ _ => Bool, fun _ _ _ => Bool, fun _ _ _ b => b⟩
def falseResults : Fam arguments := ⟨fun _ _ => False, fun _ _ _ => False, fun _ _ _ h => h⟩

def constantBody (b : Bool) : Body booleanResults :=
  ⟨fun _ _ => b, fun _ _ _ => b, fun _ _ _ => rfl⟩

theorem distinct_abstractions :
    (lam (constantBody false)).root () ≠ (lam (constantBody true)).root () := by
  intro eq
  have same := congrArg (fun f : RootFn booleanResults () => f.future true ()) eq
  exact Bool.noConfusion same

theorem no_function_to_false : ¬ (All falseResults).root () := fun f => f.2 true ()

/-- An interpretation with precisely the actual root members and the
    actual fork product cannot satisfy the single-world introduction law. -/
theorem root_model_obstruction {D : Type u} {M : Operations D} (A B : D)
    (rootMembers : (∃ x, M.mem x A) ↔ Nonempty (arguments.root ()))
    (products : (∃ f, M.mem f (M.pi A (fun _ => B))) ↔ (All falseResults).root ()) :
    ¬ Laws M := by
  intro laws
  have empty x (hx : M.mem x A) : False := (rootMembers.mp ⟨x, hx⟩).elim Empty.elim
  exact no_function_to_false (products.mp (function_from_empty laws A B empty))

/-- The fork abstraction congruence used at a root checks its value there
    and its restrictions on all future arguments at each leaf. -/
theorem lambda_congruence {Γ : Ctx.{u}} {A : Ty.{u,v+1} Γ} {B : Fam.{w+1,u,v+1} A}
    {f g : Body B} (γ : Γ.root) (here : ∀ a, f.root γ a = g.root γ a)
    (future : ∀ i a, f.leaf i (Γ.go i γ) a = g.leaf i (Γ.go i γ) a) :
    (lam f).root γ = (lam g).root γ :=
  rootFn_ext _ _ (funext here) (funext fun i => funext (future i))

#print axioms constants_on_empty
#print axioms function_from_empty
#print axioms distinct_abstractions
#print axioms root_model_obstruction
#print axioms lambda_congruence

end Owe200.CoreModel.ForkAbstraction
