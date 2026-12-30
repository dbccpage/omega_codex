import Gln.ArtinConjecture.GaloisFields.PadicGroups.ColumnAverageIteration.FirstLastOrbitalIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5y_x1iter3
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem test_phi (n r : ℕ) (lv : ℕ → ℕ) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (i : ℕ) : Q.Test ω (Phi Q n r lv Φ i) := by
  induction i with
  | zero => exact hT
  | succ i ih =>
    rw [Phi_succ]
    have := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_inert Q (c := r + 1 + i) (by omega) ih
      (ArtinGaloisProofs.TestFunctionAverage.box_cpt r ((Q.x.q : ℝ) ^ (lv i))) (ArtinGaloisProofs.TestFunctionAverage.box_meas r _) (fun _ => 1)
      (Measure.pi fun _ => Q.Dx.dx)
    unfold QL.colInt
    simpa only [one_mul] using this

theorem nRow_bound (n r j : ℕ) (x : Fin r → Q.x.K) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ c, ‖x c‖ ≤ R)
    (a b : Fin n) : ‖(Q.nRow n r j x - 1) a b‖ ≤ R := by
  simp only [QL.nRow, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simpa using hR
  · rw [if_neg hab, if_neg hab, sub_zero]
    split_ifs
    · exact hx _
    · simpa using hR

theorem q_two : (2 : ℝ) ≤ (Q.x.q : ℝ) := by
  have h := q_gt Q
  have : 1 < Q.x.q := by exact_mod_cast h
  exact_mod_cast this

theorem big_le (L : ℕ) : (L : ℝ) ≤ (Q.x.q : ℝ) ^ L := by
  have h1 : (L : ℝ) ≤ 2 ^ L := by
    have := Nat.lt_two_pow_self (n := L)
    exact_mod_cast this.le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) (q_two Q) L)

theorem step_bound (n lev M : ℕ) (dd : ℤ) (hd : 2 * (M : ℤ) + lev + ((4 * n ^ 2 : ℕ) : ℤ) ≤ dd) :
    4 * ((n : ℝ) * (Q.x.q : ℝ) ^ M) ^ 2 * (Q.x.q : ℝ) ^ (-dd) ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ)) := by
  have hq0 : (0 : ℝ) < Q.x.q := by linarith [q_gt Q]
  have hq1 : (1 : ℝ) ≤ Q.x.q := by linarith [q_gt Q]
  have e : 4 * ((n : ℝ) * (Q.x.q : ℝ) ^ M) ^ 2 * (Q.x.q : ℝ) ^ (-dd) =
      ((4 * n ^ 2 : ℕ) : ℝ) * (Q.x.q : ℝ) ^ ((M : ℤ) + M + (-dd)) := by
    rw [zpow_add₀ hq0.ne', zpow_add₀ hq0.ne', zpow_natCast]
    push_cast
    ring
  rw [e]
  have h2 : (Q.x.q : ℝ) ^ ((M : ℤ) + M + (-dd)) ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ) - ((4 * n ^ 2 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ hq1 (by omega)
  calc ((4 * n ^ 2 : ℕ) : ℝ) * (Q.x.q : ℝ) ^ ((M : ℤ) + M + (-dd))
      ≤ ((4 * n ^ 2 : ℕ) : ℝ) * (Q.x.q : ℝ) ^ (-(lev : ℤ) - ((4 * n ^ 2 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((4 * n ^ 2 : ℕ) : ℝ) / (Q.x.q : ℝ) ^ (4 * n ^ 2) * (Q.x.q : ℝ) ^ (-(lev : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq0.ne', _root_.zpow_neg (Q.x.q : ℝ) ((4 * n ^ 2 : ℕ) : ℤ), zpow_natCast,
          div_eq_mul_inv]
        ring
    _ ≤ 1 * (Q.x.q : ℝ) ^ (-(lev : ℤ)) := by
        gcongr
        rw [div_le_one (by positivity)]
        exact big_le Q _
    _ = _ := one_mul _

end ArtinGaloisProofs.a5y_x1iter3
