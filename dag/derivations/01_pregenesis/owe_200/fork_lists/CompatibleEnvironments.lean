import EnvironmentSemantics

namespace Owe200.CoreModel.Environments

open Lean Lean4Lean
universe u
variable {D : Type u}

def Compatible (E F : VEnv) := ∀ ⦃n a b⦄, E.constants n = some a → F.constants n = some b → a = b

def join (E F : VEnv) : VEnv where
  constants n := (F.constants n).orElse fun _ => E.constants n
  defeqs d := E.defeqs d ∨ F.defeqs d

theorem left_le {E F : VEnv} (ok : Compatible E F) : E ≤ join E F := by
  refine ⟨?_,Or.inl⟩
  intro n a ha
  cases h : F.constants n with
  | none => simp [join,h,ha]
  | some b => simp [join,h,ok ha h]

theorem right_le (E F : VEnv) : F ≤ join E F := ⟨fun h => by simp [join,h], Or.inr⟩

private theorem with_empty (E : VEnv) : join E .empty = E := by
  apply VEnv.ext
  · rfl
  · funext d; exact or_false _

private theorem with_equation (E F : VEnv) (d : VDefEq) :
    join E (F.addDefEq d) = (join E F).addDefEq d := by
  apply VEnv.ext
  · rfl
  · funext df
    apply propext
    exact ⟨fun x => x.elim (fun e => Or.inr (Or.inl e)) (fun y => y.elim Or.inl (fun f => Or.inr (Or.inr f))),
      fun x => x.elim (fun k => Or.inr (Or.inl k)) (fun y => y.elim Or.inl (fun f => Or.inr (Or.inr f)))⟩

/-- A shared constant was already installed. A fresh one can be appended
    after the union of the preceding declaration prefixes. -/
private theorem with_constant {E F G : VEnv} {n ci} (ins : F.addConst n ci = some G) (ok : Compatible E G) :
    join E G = join E F ∨ (join E F).addConst n ci = some (join E G) := by
  unfold VEnv.addConst at ins
  split at ins
  · contradiction
  · rename_i missing
    cases ins
    cases has : E.constants n with
    | none =>
      right
      unfold VEnv.addConst
      have prior : (join E F).constants n = none := by simp [join,missing,has]
      rw [prior]
      apply congrArg some
      apply VEnv.ext
      · funext m; by_cases h : n = m <;> simp [join,h]
      · rfl
    | some a =>
      left
      have present : a = ci := ok has (if_pos rfl)
      apply VEnv.ext
      · funext m
        by_cases h : n = m
        · subst m; simp [join,missing,has,present]
        · simp [join,h]
      · rfl

theorem ordered {E F : VEnv} (e : E.Ordered) (f : F.Ordered) (ok : Compatible E F) : (join E F).Ordered := by
  induction f with
  | empty => change (join E .empty).Ordered; rw [with_empty]; exact e
  | @const F ci n G _ typed add ih =>
    have inc := VEnv.addConst_le add
    have prior : Compatible E F := by intro n a b x y; exact ok x (inc.constants y)
    rcases with_constant add ok with same | new
    · rw [same]; exact ih prior
    · obtain ⟨l,h⟩ := typed
      exact .const (ih prior) ⟨l,h.mono (right_le E F)⟩ new
  | @defeq F d _ typed ih =>
    rw [with_equation]
    exact .defeq (ih ok) ⟨typed.1.mono (right_le E F),typed.2.mono (right_le E F)⟩

def agreeOnShared (E F : VEnv) (C C' : Symbols D) :=
  ∀ n, E.contains n → F.contains n → ∀ vs, C n vs = C' n vs

def symbols (F : VEnv) (C C' : Symbols D) : Symbols D :=
  fun n vs => if (F.constants n).isSome then C' n vs else C n vs

theorem realizes {M : Operations D} {E F : VEnv} {C C' : Symbols D} (e : E.Ordered) (f : F.Ordered)
    (me : Satisfies M C E) (mf : Satisfies M C' F) (same : agreeOnShared E F C C') :
    Satisfies M (symbols F C C') (join E F) ∧
      Agrees E C (symbols F C C') ∧ Agrees F C' (symbols F C C') := by
  have old : Agrees E C (symbols F C C') := by
    intro n en vs
    cases h : F.constants n with
    | none => simp [symbols,h]
    | some ci => simpa only [symbols,h,Option.isSome_some,if_true] using (same n en ⟨ci,h⟩ vs).symm
  have new : Agrees F C' (symbols F C C') := by
    rintro n ⟨ci,h⟩ vs; simp [symbols,h]
  have l := me.change e old
  have r := mf.change f new
  refine ⟨⟨?_,?_⟩,old,new⟩
  · intro n ci h vs us
    change (F.constants n).orElse (fun _ => E.constants n) = some ci at h
    cases entry : F.constants n with
    | none => rw [entry] at h; exact l.header h vs us
    | some b => rw [entry] at h; cases h; exact r.header entry vs us
  · intro d h vs us
    exact h.elim (fun x => l.equation x vs us) (fun x => r.equation x vs us)

#print axioms ordered
#print axioms realizes

end Owe200.CoreModel.Environments
