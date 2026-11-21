import CertifiedStream
import Lean4Lean.Theory.Typing.Env

namespace Owe200.DeclarationBridge

open Lean Lean4Lean

def present (e : Entry) : VDecl :=
  match e.mode with
  | .definition => .def e.val
  | .theoremBody | .opaqueBody => .opaque e.val

def presentations (ds : List Declaration) : Option (List VDecl) :=
  ds.mapM fun d => (read d).map present

theorem install_step {E F : VEnv} {e : Entry} (ok : Checked E e)
    (h : install E e = some F) : VDecl.WF E (present e) F := by
  obtain ⟨_, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  cases mode : e.mode <;> simp only [finish, present, mode]
  · exact .def ok.body inserted
  · exact .opaque ok.body inserted
  · exact .opaque ok.body inserted

theorem Stream.to_declarations {E F ds} (h : Stream E ds F) :
    ∃ vs, presentations ds = some vs ∧ ∀ prior, E.WF' prior → F.WF' (vs.reverse ++ prior) := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ start => start⟩
  | @cons d e E F ds G readEq ok added _ ih =>
    obtain ⟨vs, parsed, extend⟩ := ih
    refine ⟨present e :: vs, ?_, ?_⟩
    · simpa [presentations, List.mapM_cons, readEq] using congrArg (Option.map (present e :: ·)) parsed
    · intro prior start
      simpa using extend (present e :: prior) (.decl (install_step ok added) start)

theorem certified_environment {E F ds} (wf : VEnv.WF E) (pass : build E ds = some F) : VEnv.WF F := by
  obtain ⟨prior, start⟩ := wf
  obtain ⟨_, _, extend⟩ := (certified_stream pass).to_declarations
  exact ⟨_, extend prior start⟩

#print axioms Lean4Lean.VInductDecl.WF
#print axioms Lean4Lean.VEnv.addInduct
#print axioms Lean4Lean.VDecl.WF
#print axioms Lean4Lean.VDecl.WF.def
#print axioms install_step
#print axioms Stream.to_declarations
#print axioms certified_environment

end Owe200.DeclarationBridge
