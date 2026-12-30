import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.InnerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n l : ℕ}

theorem wd_app (w : List (Fin n × Fin n)) (p : Fin n × Fin n) (Φ : GL (Fin n) ℝ → ℂ) : wd (w ++ [p]) Φ = wd w (wd [p] Φ) := by
  simp [wd, List.foldr_append]

theorem ub_wd_singleton {r M : ℕ} {B : ℝ} {Φ : GL (Fin n) ℝ → ℂ} (h : HasDerivativeGrowthBound r (M + 1) B Φ) (p : Fin n × Fin n) : HasDerivativeGrowthBound r M B (wd [p] Φ) := by
  intro w hw g C hC hg
  have := h (w ++ [p]) (by simp; omega) g C hC hg
  rwa [wd_app] at this

theorem nonneg_of_ub {r M : ℕ} {B : ℝ} {Φ : GL (Fin n) ℝ → ℂ} (h : HasDerivativeGrowthBound r M B Φ) : 0 ≤ B := by
  have := h [] (Nat.zero_le _) 1 1 le_rfl (fun a b => by
    constructor
    · show ‖(1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1
      rw [one_apply]; split_ifs <;> simp
    · show ‖(1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1
      rw [one_apply]; split_ifs <;> simp)
  rw [one_pow, mul_one] at this
  exact (norm_nonneg _).trans this

theorem norm_le_sum (y : Fin l → ℝ) : ‖y‖ ≤ ∑ a, |y a| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |y a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

theorem step (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) (r : ℕ) : ∀ (M : ℕ) (F : (Fin l → ℝ) → ℂ), Bump l F →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Φ : GL (Fin n) ℝ → ℂ) B, IsSmoothOnRealGroup Φ → HasDerivativeGrowthBound r M B Φ → ∀ x y g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      ‖inn l F Φ x y g‖ * (1 + ‖y‖) ^ M ≤ A * B * C ^ (r + 2 * M) * (1 + ‖x‖) ^ r := by
  intro M
  induction M with
  | zero =>
    intro F hF
    refine ⟨(∫ ξ, ‖F ξ‖) * ((n : ℝ) ^ 2 * 3) ^ r, by positivity, fun Φ B _ hU x y g C hC hg => ?_⟩
    rw [pow_zero, mul_one, mul_zero, add_zero]
    exact base L hL p0 hp x y g hF r 0 B hU C hC hg
  | succ M ih =>
    intro F hF
    obtain ⟨A0, hA0, H0⟩ := ih F hF
    choose A1 hA1 H1 using fun a : Fin l => ih _ (bump_d hF (Pi.single a 1))
    choose A2 hA2 H2 using fun (a : Fin l) (e : Fin n) => ih _ (bump_mul p0 hp hF (mm p0 a e) (contDiffOn_mm p0 a e))
    refine ⟨A0 + ∑ a, (A1 a + ∑ _c : Fin n, ∑ _d : Fin n, ∑ e, A2 a e), add_nonneg hA0 (Finset.sum_nonneg fun a _ =>
      add_nonneg (hA1 a) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ => hA2 a e)),
      fun Φ B hΦ hU x y g C hC hg => ?_⟩
    have hB := nonneg_of_ub hU
    have hU0 : HasDerivativeGrowthBound r M B Φ := fun w hw => hU w (by omega)
    have hw : ∀ c d, IsSmoothOnRealGroup (wd [(c, d)] Φ) := fun c d => GeneralLinearForms.Proofs₂.SmoothWordDerivatives.smooth_elemDeriv hΦ c d
    set T : ℝ := B * C ^ (r + 2 * M) * (1 + ‖x‖) ^ r with hT
    have hT0 : 0 ≤ T := by positivity
    set Y : ℝ := (1 + ‖y‖) ^ M with hY
    have hY0 : 0 ≤ Y := by positivity
    set N : ℝ := ‖inn l F Φ x y g‖ with hN
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    have G0 : N * Y ≤ A0 * T := (H0 Φ B hΦ hU0 x y g C hC hg).trans (le_of_eq (by rw [hT]; ring))
    have G1 : ∀ a, ‖inn l (fun ξ => fderiv ℝ F ξ (Pi.single a 1)) Φ x y g‖ * Y ≤ A1 a * T := fun a =>
      (H1 a Φ B hΦ hU0 x y g C hC hg).trans (le_of_eq (by rw [hT]; ring))
    have G2 : ∀ a c d e, ‖inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g‖ * Y ≤ A2 a e * T := fun a c d e =>
      (H2 a e _ B (hw c d) (ub_wd_singleton hU (c, d)) x y g C hC hg).trans (le_of_eq (by rw [hT]; ring))
    have ha : ∀ a, |y a| * (N * Y) ≤ C ^ 2 * ((A1 a + ∑ _c : Fin n, ∑ _d : Fin n, ∑ e, A2 a e) * T) := by
      intro a
      have i2 : |y a| * N ≤ ‖inn l (fun ξ => fderiv ℝ F ξ (Pi.single a 1)) Φ x y g‖ + ∑ c, ∑ d, ∑ e : Fin n, C ^ 2 *
          ‖inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g‖ := by
        calc |y a| * N ≤ ‖(2 * Real.pi * I * y a) * inn l F Φ x y g‖ := by
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one, Complex.norm_ofNat,
                abs_of_pos Real.pi_pos]
              nlinarith [Real.pi_gt_three, abs_nonneg (y a)]
          _ ≤ _ := by
              rw [ibp L hL p0 hp x y g hF hΦ a]
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              refine norm_sum_le_of_le _ fun c _ => norm_sum_le_of_le _ fun d _ => norm_sum_le_of_le _ fun e _ => ?_
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [Complex.norm_real, norm_mul, sq]
              exact mul_le_mul (hg c L).2 (hg e d).1 (norm_nonneg _) (by linarith)
      calc |y a| * (N * Y) = (|y a| * N) * Y := by ring
        _ ≤ (‖inn l (fun ξ => fderiv ℝ F ξ (Pi.single a 1)) Φ x y g‖ + ∑ c, ∑ d, ∑ e : Fin n, C ^ 2 *
          ‖inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g‖) * Y := mul_le_mul_of_nonneg_right i2 hY0
        _ = ‖inn l (fun ξ => fderiv ℝ F ξ (Pi.single a 1)) Φ x y g‖ * Y + ∑ c, ∑ d, ∑ e : Fin n, C ^ 2 *
          (‖inn l (fun ξ => F ξ * (mm p0 a e ξ : ℂ)) (wd [(c, d)] Φ) x y g‖ * Y) := by
            simp only [add_mul, Finset.sum_mul, mul_assoc]
        _ ≤ C ^ 2 * (A1 a * T) + ∑ _c : Fin n, ∑ _d : Fin n, ∑ e, C ^ 2 * (A2 a e * T) := by
            refine add_le_add ((G1 a).trans (le_mul_of_one_le_left (mul_nonneg (hA1 a) hT0) hC2)) ?_
            exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (G2 a c d e) (by positivity)
        _ = _ := by simp only [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
    have hNY : 0 ≤ N * Y := mul_nonneg (norm_nonneg _) hY0
    calc N * (1 + ‖y‖) ^ (M + 1) = N * Y * (1 + ‖y‖) := by rw [pow_succ, hY]; ring
      _ ≤ N * Y * (1 + ∑ a, |y a|) := mul_le_mul_of_nonneg_left (by linarith [norm_le_sum y]) hNY
      _ = N * Y + ∑ a, |y a| * (N * Y) := by rw [mul_add, mul_one, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ ≤ C ^ 2 * (A0 * T) + ∑ a, C ^ 2 * ((A1 a + ∑ _c : Fin n, ∑ _d : Fin n, ∑ e, A2 a e) * T) :=
          add_le_add (G0.trans (le_mul_of_one_le_left (mul_nonneg hA0 hT0) hC2)) (Finset.sum_le_sum fun a _ => ha a)
      _ = (A0 + ∑ a, (A1 a + ∑ _c : Fin n, ∑ _d : Fin n, ∑ e, A2 a e)) * (C ^ 2 * T) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ = _ := by rw [hT]; ring

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_r1 → InnerIntegralDecay := by
  intro _ _ n l r M F hl hn hF
  obtain ⟨A, -, h⟩ := step (n := n) (l := l) ⟨l - 1, by omega⟩ (by show l - 1 + 1 = l; omega) ⟨l - 1, by omega⟩
    (by show l - 1 + 1 = l; omega) r M F hF
  exact ⟨A, h⟩

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
