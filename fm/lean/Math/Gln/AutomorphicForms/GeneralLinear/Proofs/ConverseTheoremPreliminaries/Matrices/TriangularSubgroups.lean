import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section tri
variable {K : Type} [Field K] {n : ℕ}

def OrderTriangularSubgroup {α : Type} [LinearOrder α] (σ : Fin n → α) : Subgroup (GL (Fin n) K) where
  carrier := {b | b.val.BlockTriangular σ}
  mul_mem' {a b} ha hb := by
    show ((a * b : GL (Fin n) K) : Matrix _ _ K).BlockTriangular σ
    rw [Units.val_mul]; exact Matrix.BlockTriangular.mul ha hb
  one_mem' := by
    show ((1 : GL (Fin n) K) : Matrix _ _ K).BlockTriangular σ
    rw [Units.val_one]; exact Matrix.blockTriangular_one
  inv_mem' {a} ha := by
    show ((a⁻¹ : GL (Fin n) K) : Matrix _ _ K).BlockTriangular σ
    rw [Matrix.coe_units_inv]
    letI := a.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular ha

abbrev UpperTriangularGL₂ : Subgroup (GL (Fin n) K) := OrderTriangularSubgroup (fun i : Fin n => i)
abbrev LT : Subgroup (GL (Fin n) K) := OrderTriangularSubgroup (fun i : Fin n => OrderDual.toDual i)

theorem mem_upperTriangularGL_iff {b : GL (Fin n) K} : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K)) ↔ ∀ a c : Fin n, c < a → b.val a c = 0 :=
  ⟨fun h a c hc => h hc, fun h a c hc => h a c hc⟩

theorem mem_LT {b : GL (Fin n) K} : b ∈ (LT : Subgroup (GL (Fin n) K)) ↔ ∀ a c : Fin n, a < c → b.val a c = 0 :=
  ⟨fun h a c hc => h (show OrderDual.toDual c < OrderDual.toDual a from hc), fun h a c hc => h a c hc⟩

theorem diag_mul {b b' : GL (Fin n) K} (hb : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K))) (hb' : b' ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K)))
    (i : Fin n) : (b * b').val i i = b.val i i * b'.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [mem_upperTriangularGL_iff.1 hb i j h, zero_mul]
    · rw [mem_upperTriangularGL_iff.1 hb' j i h, mul_zero]
  · simp

theorem diag_inv {b : GL (Fin n) K} (hb : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K))) (i : Fin n) :
    b.val i i * (b⁻¹).val i i = 1 := by
  rw [← diag_mul hb (UpperTriangularGL₂.inv_mem hb), mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]

theorem diag_ne {b : GL (Fin n) K} (hb : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K))) (i : Fin n) : b.val i i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (diag_inv hb i)

theorem unipotent_mem_upperTriangularGL {y : GL (Fin n) K} (hy : Uni y) : y ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K)) :=
  mem_upperTriangularGL_iff.2 fun a c hc => by rw [hy a c hc.le, if_neg (ne_of_gt hc)]

theorem dg_mem_upperTriangular (t : Fin n → Kˣ) : (dg t : GL (Fin n) K) ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) K)) :=
  mem_upperTriangularGL_iff.2 fun a c hc => by simp [dg, Matrix.diagonal_apply_ne _ (ne_of_gt hc)]

theorem unipotent_mul_diagonal_val_diag {y : GL (Fin n) K} (hy : Uni y) (t : Fin n → Kˣ) (i : Fin n) : (y * dg t).val i i = t i := by
  rw [Units.val_mul]; simp only [dg, Matrix.mul_diagonal]; rw [hy i i le_rfl, if_pos rfl, one_mul]

theorem uni_LT {u : GL (Fin n) K} (hu : Uni u) (h : u ∈ (LT : Subgroup (GL (Fin n) K))) : u = 1 := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  rw [Units.val_one, Matrix.one_apply]
  rcases le_or_gt c a with h1 | h1
  · exact hu a c h1
  · rw [mem_LT.1 h a c h1, if_neg (ne_of_lt h1)]

end tri
end GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl
