import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.Weight
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Matrix Modular
open scoped Matrix.Module MatrixGroups Classical

namespace SerreUniformityTheory

variable {p : ℕ} [Fact p.Prime] {A : MatMod p} {V : Submodule (ZMod p) (MatMod p)}

theorem exists_detPairing_ne_zero (hA : A ∉ V) :
    ∃ ψ, (∀ B ∈ V, detPairing B ψ = 0) ∧ detPairing A ψ ≠ 0 := by
  obtain ⟨f, ne_zero, le_ker⟩ := V.exists_le_ker_of_notMem hA
  have eq (B : MatMod p) : detPairing B (adjugate (of fun i j ↦ f (single j i 1))) = f B := by
    have expand (i j) : f (single i j (B i j)) = B i j * f (single i j 1) := by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [matrix_eq_sum_single B]
    simp [detPairing, adjugate_adjugate_fin_two, trace, Matrix.mul_apply, expand]
  exact ⟨_, fun B hB ↦ (eq B).trans (le_ker hB), (eq A).trans_ne ne_zero⟩

variable {k : Type*} [Field k] [Algebra (ZMod p) k] {v w : Fin 2 → k}

theorem smul_smul_comm (A : MatMod p) (t : k) (v : Fin 2 → k) : A • t • v = t • A • v := by
  ext
  simp [mul_add]

variable (p) in
def lineTransporter (v w : Fin 2 → k) : Submodule (ZMod p) (MatMod p) where
  carrier := {A | ∃ t : k, A • v = t • w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ⟨s + t, by rw [add_smul, hs, ht, add_smul]⟩
  smul_mem' c _ := fun ⟨t, ht⟩ ↦ ⟨c • t, by rw [smul_assoc, ht, smul_assoc]⟩

theorem det_eq_zero_of_smul_eq_zero (hv : v ≠ 0) (kills : A • v = 0) : A.det = 0 := by
  simpa [← mul_smul, adjugate_mul, hv] using congr(A.adjugate • $kills)

theorem exists_trace_eq_zero_notMem (hv : v ≠ 0) : ∃ Z ∉ lineTransporter p v w, Z.trace = 0 := by
  by_contra! trace_ne
  have line (Z : MatMod p) (hZ : Z.trace = 0) : ∃ t : k, Z • v = t • w :=
    by_contra fun notMem ↦ trace_ne Z notMem hZ
  obtain ⟨a, upper⟩ := line !![0, 1; 0, 0] (by simp)
  obtain ⟨b, lower⟩ := line !![0, 0; 1, 0] (by simp)
  obtain ⟨c, diagonal⟩ := line !![1, 0; 0, -1] (by simp)
  simp [funext_iff] at upper lower diagonal hv
  grind

theorem exists_orthogonal (hv : v ≠ 0) (le : V ≤ lineTransporter p v w) (X : MatMod p) :
    ∃ ψ ≠ 0, (∀ B ∈ V, detPairing B ψ = 0) ∧ (detPairing X ψ = 0 → X ∈ V) ∧
      ((∃ t : ZMod p, X = t • ψ) → X.det = 0) := by
  obtain ⟨A, hA, orthogonal⟩ : ∃ A ∉ V, X.det ≠ 0 → detPairing X A = 0 := by
    by_cases singular : X.det = 0
    · exact (exists_trace_eq_zero_notMem hv).imp fun Z hZ ↦ ⟨mt (le ·) hZ.1, by simp [singular]⟩
    obtain ⟨Z, hZ, traceless⟩ : ∃ Z ∉ lineTransporter p (X • v) w, Z.trace = 0 :=
      exists_trace_eq_zero_notMem (mt (det_eq_zero_of_smul_eq_zero hv) singular)
    exact ⟨Z * X, fun mem ↦ hZ ((le mem).imp fun _ ↦ (mul_smul ..).symm.trans), fun _ ↦ by
      simp [↓detPairing_comm X, detPairing, mul_assoc, mul_adjugate, traceless]⟩
  obtain ⟨ψ, contains, ne_zero, misses⟩ :
      ∃ ψ, (∀ B ∈ V, detPairing B ψ = 0) ∧ detPairing A ψ ≠ 0 ∧ (detPairing X ψ = 0 → X ∈ V) := by
    obtain ⟨ψ, hψ⟩ := exists_detPairing_ne_zero hA
    by_cases! misses : detPairing X ψ = 0 → X ∈ V
    · exact ⟨ψ, hψ.1, hψ.2, misses⟩
    obtain ⟨φ, hφ⟩ := exists_detPairing_ne_zero misses.2
    by_cases detPairing A φ = 0
    · exact ⟨ψ + φ, by grind [detPairing_comm, detPairing_add_left]⟩
    · exact ⟨φ, by grind⟩
  refine ⟨ψ, fun zero ↦ ne_zero (by simp [zero, detPairing]), contains, misses, ?_⟩
  rintro ⟨t, rfl⟩
  by_contra invertible
  obtain rfl : t = 0 := by
    simpa [detPairing_smul_left, detPairing_comm ψ, ne_zero] using orthogonal invertible
  simp at invertible

theorem pow_smul_eq {ζ : k} (h : A • v = ζ • v) (n : ℕ) : A ^ n • v = ζ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, smul_smul_comm, ih, pow_succ', mul_smul]

variable (p) in
def eigenvalueRatioSpace (v : Fin 2 → k) (ζ : k) : Submodule (ZMod p) (MatMod p) where
  carrier := {B | B.trace • v = (1 + ζ) • B • v}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_smul (trace _), add_smul (_ : MatMod p)]
  smul_mem' t A (hA : _ = _) := by simp [mul_smul, hA, smul_comm t]

theorem exists_mem_eigenvalueRatioSpace_of_ne_zero (keeps : A ∈ lineTransporter p v v)
    (ne_zero : A • v ≠ 0) : ∃ ζ : k, A ∈ eigenvalueRatioSpace p v ζ := by
  obtain ⟨t, eigen⟩ := keeps
  have t_ne : t ≠ 0 := left_ne_zero_of_smul (eigen.symm.trans_ne ne_zero)
  exact ⟨A.trace • t⁻¹ - 1, by simp [eigenvalueRatioSpace, eigen, smul_smul, t_ne]⟩

end SerreUniformityTheory
