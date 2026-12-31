import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

noncomputable def BlockKroneckerTrace.toGL {G : Type} [Group G] {n : ℕ}
    (f : G →* Matrix (Fin n) (Fin n) ℂ) : G →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  f.toHomUnits

theorem BlockKroneckerTrace.toGL_val {G : Type} [Group G] {n : ℕ}
    (f : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) :
    ((BlockKroneckerTrace.toGL f g).1 : Matrix (Fin n) (Fin n) ℂ) = f g := rfl

noncomputable def BlockKroneckerTrace.re {G : Type} [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (f : G →* Matrix ι ι ℂ) : G →* Matrix (Fin n) (Fin n) ℂ :=
  ((Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom).comp f

theorem BlockKroneckerTrace.trace_re {G : Type} [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (f : G →* Matrix ι ι ℂ) (g : G) :
    (BlockKroneckerTrace.re e f g).trace = (f g).trace := by
  simp only [BlockKroneckerTrace.re, MonoidHom.comp_apply]
  show (Matrix.reindex e e (f g)).trace = _
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => f g i i)

noncomputable def BlockKroneckerTrace.blk {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) :
    G →* Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) ℂ where
  toFun g := Matrix.fromBlocks ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ) 0 0 ((σ g).1 : Matrix (Fin c) (Fin c) ℂ)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' g h := by simp [Matrix.fromBlocks_multiply]

noncomputable def BlockKroneckerTrace.kr {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) :
    G →* Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ where
  toFun g := Matrix.kroneckerMap (· * ·) ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ) ((σ g).1 : Matrix (Fin c) (Fin c) ℂ)
  map_one' := by simp [Matrix.one_kronecker_one]
  map_mul' g h := by simp [Matrix.mul_kronecker_mul]

theorem BlockKroneckerTrace.trace_blk {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) (g : G) :
    (BlockKroneckerTrace.blk ρ σ g).trace = ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ).trace + ((σ g).1 : Matrix (Fin c) (Fin c) ℂ).trace := by
  simp [BlockKroneckerTrace.blk, Matrix.trace, Fintype.sum_sum_type]

theorem BlockKroneckerTrace.trace_kronecker_rep {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) (g : G) :
    (BlockKroneckerTrace.kr ρ σ g).trace = ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ).trace * ((σ g).1 : Matrix (Fin c) (Fin c) ℂ).trace := by
  simp only [BlockKroneckerTrace.kr, MonoidHom.coe_mk, OneHom.coe_mk]
  exact Matrix.trace_kronecker _ _

end GreenBrauerCharacters
end G
end PadicSections
