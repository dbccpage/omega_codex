/-!
G19. Five declarations. There is no sixth name `WD2-T1` and no theorem of that name.
-/

set_option autoImplicit false

namespace GrokCosmos

inductive DeclarationName where
  | related_refl
  | related_symm
  | related_trans
  | related_mono
  | related_stable
  deriving DecidableEq, Repr

def declarationTag : DeclarationName → Nat
  | .related_refl => 0
  | .related_symm => 1
  | .related_trans => 2
  | .related_mono => 3
  | .related_stable => 4

def fiveNames : List String :=
  ["related_refl", "related_symm", "related_trans", "related_mono", "related_stable"]

theorem g19_five_tags :
    declarationTag .related_refl = 0 ∧
    declarationTag .related_symm = 1 ∧
    declarationTag .related_trans = 2 ∧
    declarationTag .related_mono = 3 ∧
    declarationTag .related_stable = 4 := by
  decide

theorem g19_tags_distinct :
    declarationTag .related_refl ≠ declarationTag .related_symm ∧
    declarationTag .related_refl ≠ declarationTag .related_trans ∧
    declarationTag .related_refl ≠ declarationTag .related_mono ∧
    declarationTag .related_refl ≠ declarationTag .related_stable ∧
    declarationTag .related_symm ≠ declarationTag .related_trans ∧
    declarationTag .related_symm ≠ declarationTag .related_mono ∧
    declarationTag .related_symm ≠ declarationTag .related_stable ∧
    declarationTag .related_trans ≠ declarationTag .related_mono ∧
    declarationTag .related_trans ≠ declarationTag .related_stable ∧
    declarationTag .related_mono ≠ declarationTag .related_stable := by
  decide

theorem g19_tag_below_five (name : DeclarationName) : declarationTag name < 5 := by
  cases name <;> decide

theorem g19_list_is_five : fiveNames.length = 5 ∧ fiveNames.Nodup := by
  decide

theorem g19_no_wd2_t1 : "WD2-T1" ∉ fiveNames := by
  decide

end GrokCosmos
