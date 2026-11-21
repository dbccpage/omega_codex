import CoreSoundness
import ConLeche.SetModel.Ops

namespace Owe200.CoreModel.ClassicalSets

open Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u
variable {V : Type u} [SetTheory V]

noncomputable def operations : Operations V :=
  ⟨SetTheory.Mem, univ, SetTheory.app, lamV, piV⟩

theorem laws : Laws (operations (V := V)) where
  sort_mem := univ_mem_univ
  irrelevant hp ha hb := by
    change _ ∈ˢ univ 0 at hp
    rw [univ_zero] at hp
    exact (eq_pt_of_mem_univZero hp ha).trans (eq_pt_of_mem_univZero hp hb).symm
  pi_congr _ _ h := piV_congr h
  lam_congr _ _ h := lamV_congr h
  formation {i j A B} _ hA hB := by
    have formed := piV_mem_univ (u := i) (v := j) (A := A) (B := B) hA hB
    cases j <;> simpa [operations, Lean.Nat.imax] using formed
  intro _ _ body types := lamV_mem body (fun x hx => IsTy_of_mem_univ (types x hx))
  apply _ funMem argMem := app_mem_piV funMem argMem
  beta _ h := app_lamV h
  eta _ f types := lamV_eta f (fun x hx => IsTy_of_mem_univ (types x hx))

theorem equality_in_sets (C : Symbols V) {E : VEnv} (ord : E.Ordered) (decls : Satisfies operations C E)
    {U Γ t s A} (wf : OnCtx Γ (E.IsType U)) (h : E.IsDefEq U Γ t s A) (vs : List Nat)
    {ρ : Values V} (fits : Fits operations C vs Γ ρ) :
    eval operations C vs ρ t = eval operations C vs ρ s ∧
      eval operations C vs ρ t ∈ˢ eval operations C vs ρ A :=
  typed_equality_sound laws ord decls wf h vs fits

theorem empty_declarations (C : Symbols V) : Satisfies operations C ∅ where
  header h := by cases h
  equation h := by cases h

#print axioms laws
#print axioms equality_in_sets
#print axioms empty_declarations

end Owe200.CoreModel.ClassicalSets
