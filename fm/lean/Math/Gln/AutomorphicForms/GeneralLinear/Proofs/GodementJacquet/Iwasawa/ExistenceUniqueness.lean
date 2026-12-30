import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealCalculus.DifferentiationUnderIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral

variable {n : ℕ}

def Dec (g : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ) : Prop :=
  transposeInverse₃ o = o ∧ (∀ i, 0 < (t i).val) ∧ ∃ y, Uni y ∧ g = y * dg t * o

theorem orth {o : GL (Fin n) ℝ} (h : transposeInverse₃ o = o) : o.val * o.valᵀ = 1 := by
  rw [← GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries.inv_eq h]; exact o.val_inv

theorem alg (B κ : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ i j, j < i → B i j = 0) (hκ : κ * κᵀ = 1) (i b : Fin n) :
    (B * κ) i b - ∑ j, (if i < j then (∑ c, (B * κ) i c * κ j c) * κ j b else 0) = B i i * κ i b := by
  have h1 : ∀ j, ∑ c, (B * κ) i c * κ j c = B i j := by
    intro j
    have : (B * κ * κᵀ) i j = B i j := by rw [Matrix.mul_assoc, hκ, Matrix.mul_one]
    rw [← this, Matrix.mul_apply (M := B * κ)]; rfl
  simp only [h1]
  rw [Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB i j h]; simp [not_lt.2 h.le]
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Dec.row {g o : GL (Fin n) ℝ} {t : Fin n → ℝˣ} (H : Dec g t o) (i b : Fin n) :
    g.val i b - ∑ j, (if i < j then (∑ c, g.val i c * o.val j c) * o.val j b else 0) = (t i).val * o.val i b := by
  obtain ⟨ho, -, y, hy, rfl⟩ := H
  have := alg (y * dg t).val o.val (fun i j hj => by
    rw [Units.val_mul]; show (y.val * diagonal fun i => (t i : ℝ)) i j = _
    rw [mul_diagonal, hy i j hj.le, if_neg hj.ne', zero_mul]) (orth ho) i b
  rw [GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries.diag_mul y t hy i] at this
  exact this

theorem nrm {o : GL (Fin n) ℝ} (h : transposeInverse₃ o = o) (i : Fin n) : ∑ b, o.val i b ^ 2 = 1 := by
  have := congrFun (congrFun (orth h) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun b _ => by rw [transpose_apply, sq]

theorem uniq {g o o' : GL (Fin n) ℝ} {t t' : Fin n → ℝˣ} (H : Dec g t o) (H' : Dec g t' o') : t = t' ∧ o = o' := by
  have key : ∀ m : ℕ, ∀ i : Fin n, n - i.val ≤ m → t i = t' i ∧ ∀ b, o.val i b = o'.val i b := by
    intro m
    induction m with
    | zero => intro i hi; have := i.2; omega
    | succ m ih =>
      intro i hi
      have e : ∀ b, (t i).val * o.val i b = (t' i).val * o'.val i b := by
        intro b
        rw [← H.row, ← H'.row]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · have hj := (ih j (by have : i.val < j.val := hij; omega)).2
          simp only [hj]
        · rfl
      have h2 : (t i).val ^ 2 = (t' i).val ^ 2 := by
        have a1 : ∑ b, ((t i).val * o.val i b) ^ 2 = (t i).val ^ 2 := by
          simp only [mul_pow]; rw [← Finset.mul_sum, nrm H.1, mul_one]
        have a2 : ∑ b, ((t' i).val * o'.val i b) ^ 2 = (t' i).val ^ 2 := by
          simp only [mul_pow]; rw [← Finset.mul_sum, nrm H'.1, mul_one]
        rw [← a1, ← a2]; simp only [e]
      have h3 : (t i).val = (t' i).val := by
        have p1 := H.2.1 i
        have p2 := H'.2.1 i
        nlinarith
      refine ⟨Units.ext h3, fun b => ?_⟩
      have := e b
      rw [h3] at this
      exact mul_left_cancel₀ (t' i).ne_zero this
  refine ⟨funext fun i => (key n i (Nat.sub_le _ _)).1, Units.ext (Matrix.ext fun i b => (key n i (Nat.sub_le _ _)).2 b)⟩

theorem dg_mul_eq_dg_mul_dg (t t' : Fin n → ℝˣ) : dg (t * t') = dg t * dg t' := by
  apply Units.ext
  show (diagonal fun i => (((t * t') i : ℝˣ) : ℝ)) = (diagonal fun i => (t i : ℝ)) * diagonal fun i => (t' i : ℝ)
  rw [diagonal_mul_diagonal]; rfl

theorem ex (hw : InverseTransposeLongWeylRules) (g : GL (Fin n) ℝ) : ∃ t o, Dec g t o := by
  obtain ⟨y, t, x, hy, hx, he⟩ := GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries.exists_iwasawa_decomposition₁₂ hw g
  let t' : Fin n → ℝˣ := fun i => Units.mk0 |(t i).val| (abs_ne_zero.2 (t i).ne_zero)
  let ε : Fin n → ℝˣ := fun i => (t' i)⁻¹ * t i
  have hε : ∀ i, (ε i)⁻¹ = ε i := by
    intro i
    have : ε i * ε i = 1 := by
      apply Units.ext
      have h0 : |(t i).val| ≠ 0 := abs_ne_zero.2 (t i).ne_zero
      show |(t i).val|⁻¹ * (t i).val * (|(t i).val|⁻¹ * (t i).val) = 1
      have : (t i).val * (t i).val = |(t i).val| * |(t i).val| := (abs_mul_abs_self _).symm
      field_simp
      nlinarith
    exact inv_eq_of_mul_eq_one_left this
  have ht : t = t' * ε := by funext i; simp [ε]
  have hd : transposeInverse₃ (dg ε) = dg ε := by
    apply Units.ext
    show (diagonal fun i => (((ε i)⁻¹ : ℝˣ) : ℝ))ᵀ = diagonal fun i => (ε i : ℝ)
    rw [diagonal_transpose]; simp only [hε]
  refine ⟨t', dg ε * x, ?_, fun i => abs_pos.2 (t i).ne_zero, y, hy, ?_⟩
  · rw [((hw ℝ n).1 _ _).1, hd, hx]
  · rw [he, ht, dg_mul_eq_dg_mul_dg]; group

end GeneralLinearForms.GodementJacquet.SmoothIwasawaDecomposition
