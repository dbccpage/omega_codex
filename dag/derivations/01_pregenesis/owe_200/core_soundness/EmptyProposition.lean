import ClassicalSets
import EnvironmentSemantics
import FivePrinciples

namespace Owe200.CoreModel.EmptyProposition

open Lean Lean4Lean Owe200.DeclarationBridge ConLeche ConLeche.SetTheory
open Owe200.CoreModel.ClassicalSets

/-- The corrected source declaration for False has just its type former as
    a header. The virtual environment here installs that header. -/
def base : VEnv :=
  ⟨fun n => if ``False = n then some ⟨0, .sort .zero⟩ else none, fun _ => False⟩

theorem source_header : addHeaders .empty [sourceDecl% False] = some base := by rfl

theorem ordered : base.Ordered := addHeaders_ordered .empty source_header

universe u
variable (V : Type u) [SetTheory V]

noncomputable def symbols : Symbols V := fun _ _ => empty

theorem realized : Satisfies operations (symbols V) base where
  header {n ci} entry vs size := by
    change (if ``False = n then some _ else none) = some ci at entry
    split at entry
    · cases Option.some.inj entry
      exact empty_mem_univ 0
    · cases entry
  equation hd := by cases hd

include V

/-- Every ordinary extension conserves the emptiness of this published
    header. This excludes every virtual derivation in the final environment,
    including derivations outside the inference algorithm's search. -/
theorem no_virtual_false {F ds U} (stream : Stream base ds F) :
    ¬ ∃ p, F.HasType U [] p (.const ``False []) := by
  obtain ⟨C, model, agree⟩ := stream_meaning laws ordered (realized V) stream
  rintro ⟨p, proof⟩
  have member := typing_sound (Γ := []) laws (stream.ordered ordered) model trivial proof []
    (ρ := fun _ => empty) trivial
  change _ ∈ˢ C ``False [] at member
  rw [agree ``False ⟨_, rfl⟩ []] at member
  exact not_mem_empty _ member

/-- Corrected source syntax, exact declared result, and a successful virtual
    certificate for an ordinary extension. The implication requires no
    completeness assumption on the certificate procedure. -/
theorem no_source_certificate {ds F U} (built : build base ds = some F) (p : Expr) :
    ¬ ∃ term, lower U p = some term ∧
      inferredType F U.length [] term = some (.const ``False []) := by
  rintro ⟨term, _, checked⟩
  exact no_virtual_false V (certified_stream built) ⟨term, inferred_hasType checked⟩

#print axioms source_header
#print axioms ordered
#print axioms realized
#print axioms no_virtual_false
#print axioms no_source_certificate

end Owe200.CoreModel.EmptyProposition
