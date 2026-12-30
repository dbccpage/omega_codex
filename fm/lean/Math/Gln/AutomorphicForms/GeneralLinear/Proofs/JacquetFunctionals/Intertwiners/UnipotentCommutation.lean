import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.PolarIntegration

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

set_option linter.unusedSimpArgs false

theorem uni_mul {y y' : GL (Fin n) 𝕜} (h : Uni y) (h' : Uni y') : Uni (y * y') := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [h a a le_rfl, if_pos rfl, one_mul, h' a b hab]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with l | l
    · rw [h a k l.le, if_neg (ne_of_gt l), zero_mul]
    · rw [h' k b (hab.trans l.le), if_neg (ne_of_gt (lt_of_le_of_lt hab l)), mul_zero]
  · simp

theorem ex_up {p q : Fin n} (h : p ≠ q) (x : 𝕜) : ex (single p q x) = up p q h x := Units.ext (ex_val h x)

theorem up_add {p q : Fin n} (h : p ≠ q) (x z : 𝕜) : up p q h x * up p q h z = up p q h (x + z) := by
  apply Units.ext
  show of (blk p q 1 x 0 1) * of (blk p q 1 z 0 1) = of (blk p q 1 (x + z) 0 1)
  rw [blk_mul h]; congr 2 <;> ring

theorem up_zero {p q : Fin n} (h : p ≠ q) : up p q h (0 : 𝕜) = 1 := Units.ext (blk_one p q)

theorem up_val {p q : Fin n} (h : p ≠ q) (x : 𝕜) : (up p q h x).val = 1 + single p q x := by
  ext a b
  show blk p q 1 x 0 1 a b = _
  simp only [Matrix.add_apply, one_apply, single_apply, blk]
  split_ifs <;> first | (simp; done) | (exfalso; simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq] at *; omega)

theorem up_l {p q : Fin n} (h : p ≠ q) (x : 𝕜) (g : GL (Fin n) 𝕜) (i j : Fin n) :
    (up p q h x * g).val i j = g.val i j + if i = p then x * g.val q j else 0 := by
  rw [Units.val_mul, up_val, add_mul, one_mul, Matrix.add_apply]
  congr 1
  split_ifs with e
  · subst e; simp
  · rw [single_mul_apply_of_ne]; exact e

theorem up_r {p q : Fin n} (h : p ≠ q) (x : 𝕜) (g : GL (Fin n) 𝕜) (i j : Fin n) :
    (g * up p q h x).val i j = g.val i j + if j = q then g.val i p * x else 0 := by
  rw [Units.val_mul, up_val, mul_add, mul_one, Matrix.add_apply]
  congr 1
  split_ifs with e
  · subst e; simp
  · rw [mul_single_apply_of_ne]; exact e

theorem swapMatrix_mul_self₂ {p q : Fin n} (h : p ≠ q) : (transpositionMatrix₂ p q : GL (Fin n) 𝕜) * transpositionMatrix₂ p q = 1 := by
  apply Units.ext
  rw [Units.val_mul, swapMatrix_val h, blk_mul h, Units.val_one, ← blk_one p q]
  congr 2 <;> ring

theorem swapMatrix_mul_apply₂ (p q : Fin n) (g : GL (Fin n) 𝕜) (i j : Fin n) : (transpositionMatrix₂ p q * g).val i j = g.val (Equiv.swap p q i) j := by
  rw [Units.val_mul]; simp [transpositionMatrix₂, ArchimedeanWhittaker.pm, Matrix.mul_apply, Matrix.one_apply]

theorem mul_sw_val_apply (p q : Fin n) (g : GL (Fin n) 𝕜) (i j : Fin n) : (g * transpositionMatrix₂ p q).val i j = g.val i (Equiv.swap p q j) := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap p q j)]
  · simp [transpositionMatrix₂, ArchimedeanWhittaker.pm, Matrix.one_apply]
  · intro k _ hk
    have : Equiv.swap p q k ≠ j := fun e => hk (by rw [← e, Equiv.swap_apply_self])
    simp [transpositionMatrix₂, ArchimedeanWhittaker.pm, Matrix.one_apply, this]
  · simp

theorem conj_uni {p q : Fin n} (hq : p.val + 1 = q.val) (M : GL (Fin n) 𝕜) (hM : Uni M) (h0 : M.val p q = 0) : Uni (transpositionMatrix₂ p q * M * transpositionMatrix₂ p q) := by
  intro i j hij
  rw [mul_sw_val_apply, swapMatrix_mul_apply₂]
  by_cases e : i = j
  · subst e; rw [hM _ _ le_rfl]; simp
  rw [if_neg e]
  by_cases c : Equiv.swap p q j ≤ Equiv.swap p q i
  · rw [hM _ _ c, if_neg (fun e' => e ((Equiv.swap p q).injective e'))]
  · have : i = q ∧ j = p := by
      simp only [Equiv.swap_apply_def] at c
      split_ifs at c <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq, not_le] at * <;> omega
    rw [this.1, this.2]; simpa using h0

theorem rootUnipotent_conj_apply_eq_zero {p q : Fin n} (hl : p < q) (m : GL (Fin n) 𝕜) (um : Uni m) (m0 : m.val p q = 0) (x : 𝕜) :
    (up p q hl.ne x * m * up p q hl.ne (-x)).val p q = 0 := by
  rw [up_r, if_pos rfl, up_l, up_l, if_pos rfl, m0, um q q le_rfl, um p p le_rfl, um q p hl.le, if_neg hl.ne.symm]
  simp

theorem move {p q : Fin n} (hq : p.val + 1 = q.val) (h : p ≠ q) (y : GL (Fin n) 𝕜) (hy : Uni y) (x : 𝕜) :
    ∃ y' : GL (Fin n) 𝕜, Uni y' ∧ transpositionMatrix₂ p q * up p q h x * y = y' * (transpositionMatrix₂ p q * up p q h (x + y.val p q)) := by
  have hl : p < q := by rw [Fin.lt_def]; omega
  set c := y.val p q with hc
  set m := up p q h (-c) * y with hm
  have um : Uni m := uni_mul (up_uni hl _) hy
  set M := up p q h (x + c) * m * up p q h (-(x + c)) with hMd
  have uM : Uni M := uni_mul (uni_mul (up_uni hl _) um) (up_uni hl _)
  have m0 : m.val p q = 0 := by
    rw [hm, up_l, if_pos rfl, hy q q le_rfl, if_pos rfl, ← hc]; ring
  have M0 : M.val p q = 0 := by
    exact rootUnipotent_conj_apply_eq_zero hl m um m0 _
  refine ⟨transpositionMatrix₂ p q * M * transpositionMatrix₂ p q, conj_uni hq M uM M0, ?_⟩
  have e1 : transpositionMatrix₂ p q * M * transpositionMatrix₂ p q * (transpositionMatrix₂ p q * up p q h (x + c)) = transpositionMatrix₂ p q * M * (transpositionMatrix₂ p q * transpositionMatrix₂ p q) * up p q h (x + c) := by group
  rw [e1, swapMatrix_mul_self₂ h, mul_one, hMd, hm]
  have e2 : transpositionMatrix₂ p q * (up p q h (x + c) * (up p q h (-c) * y) * up p q h (-(x + c))) * up p q h (x + c) =
      transpositionMatrix₂ p q * (up p q h (x + c) * up p q h (-c)) * y * (up p q h (-(x + c)) * up p q h (x + c)) := by group
  rw [e2, up_add, up_add, neg_add_cancel, up_zero, mul_one, add_neg_cancel_right]

end GeneralLinearForms.Proofs₂.IntertwinerConvergentEquivariance
