import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

theorem trace_reindex_complex {p q : Type} [Fintype p] [Fintype q] (e : p ≃ q)
    (A : Matrix p p ℂ) : trace (reindex e e A) = trace A := by
  simp only [trace, reindex_apply, submatrix_apply, diag]
  exact Equiv.sum_comp e.symm (fun i => A i i)

theorem exists_generalLinearGroup_rep_trace_eq {G : Type} [Group G] {p : Type} [Fintype p] [DecidableEq p]
    (A : G →* Matrix p p ℂ) :
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin (Fintype.card p)) ℂ,
      ∀ g, trace ((ρ g).1 : Matrix _ _ ℂ) = trace (A g) := by
  let e := Fintype.equivFin p
  let R : Matrix p p ℂ →* Matrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) ℂ :=
    (reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom.toMonoidHom
  refine ⟨(R.comp A).toHomUnits, fun g => ?_⟩
  show trace (R (A g)) = _
  exact trace_reindex_complex e (A g)

noncomputable def MatrixRepBlockSum {G : Type} [Group G] {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : G →* Matrix p p ℂ) (B : G →* Matrix q q ℂ) :
    G →* Matrix (p ⊕ q) (p ⊕ q) ℂ where
  toFun g := fromBlocks (A g) 0 0 (B g)
  map_one' := by simp [fromBlocks_one]
  map_mul' g h := by simp [fromBlocks_multiply]

theorem matrixRepBlockSum_trace {G : Type} [Group G] {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : G →* Matrix p p ℂ) (B : G →* Matrix q q ℂ) (g : G) :
    trace (MatrixRepBlockSum A B g) = trace (A g) + trace (B g) := by
  simp [MatrixRepBlockSum, trace, Fintype.sum_sum_type]

end GreenBrauerCharacters
end G
end PadicSections
