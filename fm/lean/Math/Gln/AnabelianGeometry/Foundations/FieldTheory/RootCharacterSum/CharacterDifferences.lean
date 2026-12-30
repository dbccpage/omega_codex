import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def rc2DBlk (a b : ℕ) :
    Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ →* Matrix (Fin (a + b)) (Fin (a + b)) ℂ where
  toFun M := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M.1 0 0 M.2)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' M N := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [← Matrix.reindexLinearEquiv_apply ℂ ℂ, ← Matrix.reindexLinearEquiv_apply ℂ ℂ,
      ← Matrix.reindexLinearEquiv_apply ℂ ℂ, Matrix.reindexLinearEquiv_mul,
      Matrix.fromBlocks_multiply]
    simp

theorem rc2DBlk_trace (a b : ℕ) (M : Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ) :
    Matrix.trace (rc2DBlk a b M) = Matrix.trace M.1 + Matrix.trace M.2 := by
  simp only [rc2DBlk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun i => Matrix.fromBlocks M.1 0 0 M.2 i i),
    Fintype.sum_sum_type]
  simp

theorem diffChar_mono {K : Type} [Field K] {H N N' : Subgroup (HE.GK K)} {Th : HE.GK K → ℂ}
    (hle : N' ≤ N) (h : HE.DiffChar H N Th) : HE.DiffChar H N' Th := by
  obtain ⟨n₁, n₂, r₁, r₂, hk, ht⟩ := h
  exact ⟨n₁, n₂, r₁, r₂, fun x hx => hk x (hle hx), ht⟩

theorem diffChar_zero {K : Type} [Field K] (H N : Subgroup (HE.GK K)) :
    HE.DiffChar H N (fun _ => 0) := by
  refine ⟨0, 0, 1, 1, fun _ _ => ⟨rfl, rfl⟩, fun x => ?_⟩
  simp [Matrix.trace]

theorem diffChar_add {K : Type} [Field K] {H N : Subgroup (HE.GK K)} {Th Th' : HE.GK K → ℂ}
    (h : HE.DiffChar H N Th) (h' : HE.DiffChar H N Th') :
    HE.DiffChar H N (fun g => Th g + Th' g) := by
  obtain ⟨n₁, n₂, r₁, r₂, hk, ht⟩ := h
  obtain ⟨n₁', n₂', r₁', r₂', hk', ht'⟩ := h'
  let s₁ : H →* Matrix.GeneralLinearGroup (Fin (n₁ + n₁')) ℂ :=
    (Units.map (rc2DBlk n₁ n₁')).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (r₁.prod r₁'))
  let s₂ : H →* Matrix.GeneralLinearGroup (Fin (n₂ + n₂')) ℂ :=
    (Units.map (rc2DBlk n₂ n₂')).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (r₂.prod r₂'))
  refine ⟨n₁ + n₁', n₂ + n₂', s₁, s₂, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨a1, a2⟩ := hk x hx
    obtain ⟨b1, b2⟩ := hk' x hx
    constructor
    · simp only [s₁, MonoidHom.comp_apply, MonoidHom.prod_apply, a1, b1, Prod.mk_one_one, map_one]
    · simp only [s₂, MonoidHom.comp_apply, MonoidHom.prod_apply, a2, b2, Prod.mk_one_one, map_one]
  · have e1 : ((s₁ x : Matrix.GeneralLinearGroup (Fin (n₁ + n₁')) ℂ) : Matrix _ _ ℂ) =
        rc2DBlk n₁ n₁' ((r₁ x : Matrix _ _ ℂ), (r₁' x : Matrix _ _ ℂ)) := rfl
    have e2 : ((s₂ x : Matrix.GeneralLinearGroup (Fin (n₂ + n₂')) ℂ) : Matrix _ _ ℂ) =
        rc2DBlk n₂ n₂' ((r₂ x : Matrix _ _ ℂ), (r₂' x : Matrix _ _ ℂ)) := rfl
    simp only
    rw [e1, e2, rc2DBlk_trace, rc2DBlk_trace, ht x, ht' x]
    ring

theorem diffChar_sum {K : Type} [Field K] {H N : Subgroup (HE.GK K)} {k : ℕ}
    {Th : Fin k → HE.GK K → ℂ} (h : ∀ j, HE.DiffChar H N (Th j)) :
    HE.DiffChar H N (fun g => ∑ j, Th j g) := by
  induction k with
  | zero => simpa using diffChar_zero H N
  | succ k ih =>
    have := diffChar_add (ih (Th := fun j => Th j.castSucc) (fun j => h _)) (h (Fin.last k))
    simpa [Fin.sum_univ_castSucc] using this

end G
end PadicSections

end
