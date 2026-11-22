import CompatibleEnvironments
import CertifiedStream
import TargetEnvironment

namespace Owe200.CoreModel.Environments

open Lean Lean4Lean Owe200.DeclarationBridge

def familyName (k : Nat) (suffix : String) : Name := .str (.num `Owe200Review k) suffix

private def index : Name → Nat | .str (.num _ k) _ => k | _ => 0

/-- An ordered reference environment has a finite declaration history.
    One bound works simultaneously for every suffix at the chosen numeric prefix. -/
private theorem bound {E : VEnv} (ord : E.Ordered) :
    ∃ b : Nat, ∀ n, E.contains n → index n < b := by
  induction ord with
  | empty => exact ⟨0,fun _ ⟨_,h⟩ => nomatch h⟩
  | @const E n ci F _ _ ins ih =>
    obtain ⟨b,limit⟩ := ih
    refine ⟨max b (index n + 1),?_⟩
    unfold VEnv.addConst at ins
    split at ins
    · contradiction
    cases ins
    rintro m ⟨c,h⟩
    change (if n = m then some ci else E.constants m) = some c at h
    split at h
    · rename_i eq; subst m
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (limit _ ⟨c,h⟩) (Nat.le_max_left _ _)
  | defeq _ _ ih => exact ih

theorem fresh_family {E : VEnv} (ord : E.Ordered) : ∃ k, ∀ s, E.constants (familyName k s) = none := by
  obtain ⟨k,h⟩ := bound ord
  refine ⟨k,fun s => ?_⟩
  cases lookup : E.constants (familyName k s) with
  | none => rfl
  | some ci => exact False.elim ((Nat.lt_irrefl _) (h _ ⟨ci,lookup⟩))

def sample (k : Nat) : Declaration := .defnDecl
  { name := familyName k "Alias", levelParams := [], type := mkSort 1, value := mkSort 0,
    hints := .abbrev, safety := .safe }

theorem sample_allowed (k : Nat) : Owe200.TargetEnvironment.allowed (sample k) = true := rfl

private def asEntry (k : Nat) : Entry :=
  ⟨.definition,⟨⟨⟨0,.sort (.succ .zero)⟩,familyName k "Alias"⟩,.sort .zero⟩⟩

/-- The obstruction already occurs for a safe, transparent definition
    whose type and body contain no constants. Extending the environment recovers the judgment. -/
theorem no_fixed_name_catalogue {E : VEnv} (ord : E.Ordered) :
    ∃ k F, Stream E [sample k] F ∧
      F.IsDefEq 0 [] (.const (familyName k "Alias") []) (.sort .zero) (.sort (.succ .zero)) ∧
      ∀ U Γ ls A, OnCtx Γ (E.IsType U) → ¬ E.HasType U Γ (.const (familyName k "Alias") ls) A := by
  obtain ⟨k,fresh⟩ := fresh_family ord
  let e := asEntry k
  have readOk : read (sample k) = some e := rfl
  have safe : Checked E e := ⟨.sort trivial,fun h => nomatch h⟩
  have installable : ∃ F, install E e = some F := by
    unfold install VEnv.addConst
    change ∃ F, (match E.constants (familyName k "Alias") with
      | some _ => (none : Option VEnv)
      | none => some { E with constants := fun n => if familyName k "Alias" = n then some e.val.toVConstant else E.constants n }
      ).map (fun b => finish b e) = some F
    rw [fresh]; exact ⟨_,rfl⟩
  obtain ⟨F,added⟩ := installable
  refine ⟨k,F,.cons readOk safe added .nil,definition_delta (e := e) rfl added 0 [] [] (by simp) rfl,?_⟩
  intro U Γ ls A wf typed
  obtain ⟨ci,found⟩ := supported_typed ord wf typed
  rw [fresh] at found
  cases found

#print axioms sample_allowed
#print axioms fresh_family
#print axioms no_fixed_name_catalogue

end Owe200.CoreModel.Environments
