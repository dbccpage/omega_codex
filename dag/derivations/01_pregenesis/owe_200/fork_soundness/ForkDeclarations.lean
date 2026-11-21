import ForkSoundness
import EnvironmentSemantics

namespace Owe200.ForkSets

open Lean4Lean ConLeche Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V] {C : Symbols (Value V)} {E : VEnv}

private theorem level_params (vs : List Nat) : (VLevel.params vs.length).map (fun l => l.eval vs) = vs := by
  apply List.ext_getElem
  · simp [VLevel.params]
  · intro i h₁ h₂
    simp [VLevel.params, VLevel.eval, List.getD_eq_getElem?_getD, h₂]

/-- The existing ordinary declaration installer gives each new name its
    checked body's value. Its typing step here uses the fork theorem. -/
theorem installed_meaning {F : VEnv} {e : Entry} (ord : E.Ordered) (ok : Satisfies operations C E)
    (typed : Checked E e) (installed : install E e = some F) :
    Satisfies operations (addSymbol operations C e) F ∧ Agrees E C (addSymbol operations C e) := by
  obtain ⟨base, inserted, rfl⟩ := Option.map_eq_some_iff.mp installed
  have fresh : E.constants e.val.name = none := by
    cases h : E.constants e.val.name with
    | none => rfl
    | some ci => simp [VEnv.addConst, h] at inserted
  have agree : Agrees E C (addSymbol operations C e) := by
    intro n ⟨ci, found⟩ vs
    have ne : n ≠ e.val.name := by rintro rfl; rw [fresh] at found; cases found
    exact if_neg ne
  have ⟨_, typehood⟩ := typed.body.isType ord (Γ := []) trivial
  have hType := supported_typed (Γ := []) ord trivial typehood
  have hBody := supported_typed (Γ := []) ord trivial typed.body
  have baseModel := (ok.change ord agree).add_header inserted (fun vs _ => by
    rw [eval_symbols agree vs _ hType]
    simp only [addSymbol]
    exact typing_sound (Γ := []) ord ok trivial typed.body vs (ρ := fun _ => operations.sort 0) trivial)
  refine ⟨?_, agree⟩
  cases mode : e.mode with
  | theoremBody | opaqueBody => simpa [finish, mode] using baseModel
  | definition =>
    change Satisfies operations (addSymbol operations C e) (finish base e)
    rw [finish, mode]
    refine ⟨baseModel.header, ?_⟩
    intro df hd vs arity
    rcases hd with rfl | prior
    · change addSymbol operations C e e.val.name ((VLevel.params e.val.uvars).map (fun l => l.eval vs)) =
        eval operations (addSymbol operations C e) vs _ e.val.value
      change vs.length = e.val.uvars at arity
      rw [← arity, level_params, eval_symbols agree vs _ hBody]
      simp [addSymbol]
    · exact baseModel.equation prior vs arity

theorem stream_meaning {F : VEnv} {ds : List Lean.Declaration} (ord : E.Ordered) (ok : Satisfies operations C E)
    (stream : Stream E ds F) : ∃ C', Satisfies operations C' F ∧ Agrees E C C' := by
  induction stream generalizing C with
  | nil => exact ⟨C, ok, fun _ _ _ => rfl⟩
  | cons _ typed installed _ ih =>
    obtain ⟨next, agrees⟩ := installed_meaning ord ok typed installed
    obtain ⟨C', done, after⟩ := ih (install_ordered ord typed installed) next
    exact ⟨C', done, fun n ⟨ci, found⟩ vs => (after n ⟨ci, (install_extends installed).constants found⟩ vs).trans
      (agrees n ⟨ci, found⟩ vs)⟩

#print axioms installed_meaning
#print axioms stream_meaning

end Owe200.ForkSets
