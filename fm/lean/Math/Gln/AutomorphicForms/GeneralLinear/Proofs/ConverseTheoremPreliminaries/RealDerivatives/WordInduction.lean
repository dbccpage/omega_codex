import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.MeanValue

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WordLengthInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {n : ℕ}

theorem coef (y : GL (Fin n) ℝ) (ε : ℝ) (h0 : 0 ≤ ε) (hn : ((n : ℝ) + 1) * ε ≤ 1 / 4) (hy : ∀ a b, |(y.val - 1) a b| ≤ ε)
    (p q : Fin n × Fin n) : |y.inv q.1 p.1 * y.val p.2 q.2 - (1 : Matrix (Fin n) (Fin n) ℝ) q.1 p.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2|
      ≤ (4 * n + 1) * ε := by
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hnn h0]
  have k1 := (near y ε h0 hn hy).2 q.1 p.1
  have k2 := hy p.2 q.2
  rw [Matrix.sub_apply] at k1 k2
  set a := y.inv q.1 p.1
  set b := y.val p.2 q.2
  set i := (1 : Matrix (Fin n) (Fin n) ℝ) q.1 p.1 with hi
  set j := (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 with hj
  have e : a * b - i * j = i * (b - j) + (a - i) * j + (a - i) * (b - j) := by ring
  have li : |i| ≤ 1 := one_le _ _
  have lj : |j| ≤ 1 := one_le _ _
  have t1 : |i * (b - j)| ≤ ε := by
    rw [abs_mul]; calc _ ≤ 1 * ε := mul_le_mul li k2 (abs_nonneg _) zero_le_one
      _ = ε := one_mul _
  have t2 : |(a - i) * j| ≤ 2 * n * ε := by
    rw [abs_mul]; calc _ ≤ 2 * n * ε * 1 := mul_le_mul k1 lj (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have t3 : |(a - i) * (b - j)| ≤ 2 * n * ε := by
    rw [abs_mul]; calc _ ≤ 2 * n * ε * 1 := mul_le_mul k1 (k2.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [e]
  have := abs_add_le (i * (b - j) + (a - i) * j) ((a - i) * (b - j))
  have := abs_add_le (i * (b - j)) ((a - i) * j)
  linarith

theorem diff_eq (f : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) : (fun x : GL (Fin n) ℝ => f (x * y) - f x) = (-1 : ℂ) • f + RealRightTranslate y f := by
  funext x; simp [RealRightTranslate]; ring

theorem letter (h1 : St_r1) (f : GL (Fin n) ℝ → ℂ) (hS : IsSmoothOnRealGroup f) (y : GL (Fin n) ℝ) (p : Fin n × Fin n) :
    wd [p] ((-1 : ℂ) • f + RealRightTranslate y f) = ∑ q : Fin n × Fin n,
      (((y.inv q.1 p.1 * y.val p.2 q.2 - (1 : Matrix (Fin n) (Fin n) ℝ) q.1 p.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 : ℝ)) : ℂ) •
        RealRightTranslate y (wd [q] f) + ((-1 : ℂ) • wd [p] f + RealRightTranslate y (wd [p] f)) := by
  rw [((h1 n f hS).2.2.1 _ (-1) ((h1 n f hS).2.1 y)).2 [p]]
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [((h1 n f hS).2.2.2.1 p).2.2 y x, Fintype.sum_prod_type]
  have e : ∑ c : Fin n, ∑ d : Fin n, (((1 : Matrix (Fin n) (Fin n) ℝ) c p.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 d : ℝ) : ℂ) *
      wd [(c, d)] f (x * y) = wd [p] f (x * y) := by
    rw [Finset.sum_eq_single p.1 (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Matrix.one_apply, hc]) (by simp),
      Finset.sum_eq_single p.2 (fun d _ hd => by simp [Matrix.one_apply, Ne.symm hd]) (by simp)]
    simp
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  ring

theorem step (h1 : St_r1) (h3 : InducedDerivativeBounds) (χ : ℕ → ℝˣ → ℂ) (hχ : Mod χ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : GL (Fin n) ℝ → ℂ) (B : ℝ)
    (y : GL (Fin n) ℝ) (ε : ℝ), Ind χ f → IsSmoothOnRealGroup f → 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, |(y.val - 1) a b| ≤ ε) → HasOrthogonalDerivativeBound (N + 1) f B →
    HasOrthogonalDerivativeBound N (fun x : GL (Fin n) ℝ => f (x * y) - f x) (A * ε * B) := by
  obtain ⟨A0, hA0, hb⟩ := base (n := n) h1 h3 χ hχ
  induction N with
  | zero =>
    refine ⟨A0, hA0, fun f B y ε hI hS h0 hn hy hB w hw x hx => ?_⟩
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hb f B y ε hI hS h0 hn hy hB x hx
  | succ N ih =>
    obtain ⟨A1, hA1, ih⟩ := ih
    obtain ⟨A', hA', hr⟩ := r3' (n := n) h3 χ hχ N
    refine ⟨A0 + n * n * (4 * n + 1) * A' + A1, by positivity, fun f B y ε hI hS h0 hn hy hB w hw x hx => ?_⟩
    have hB0 := nonneg_of_derivBound hB
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, p, rfl⟩
    · have k := hb f B y ε hI hS h0 hn hy (derivBound_of_le (by omega) hB) x hx
      have : 0 ≤ (n * n * (4 * n + 1) * A' + A1) * ε * B := by positivity
      have e : (A0 + n * n * (4 * n + 1) * A' + A1) * ε * B = A0 * ε * B + (n * n * (4 * n + 1) * A' + A1) * ε * B := by ring
      rw [e]
      exact k.trans (by linarith)
    · have hw' : w.length ≤ N := by simp at hw; omega
      have hq := fun q => (h1 n f hS).2.2.2.1 q
      have hSq : ∀ q, IsSmoothOnRealGroup (RealRightTranslate y (wd [q] f)) := fun q => (h1 n _ (hq q).1).2.1 y
      have hSp : IsSmoothOnRealGroup ((-1 : ℂ) • wd [p] f + RealRightTranslate y (wd [p] f)) := ((h1 n _ (hq p).1).2.2.1 _ (-1) (hSq p)).1
      rw [diff_eq, wd_app, letter h1 f hS y p, (lin_sum h1 Finset.univ _ _ hSq _ hSp).2 w, ← diff_eq]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have t2 := ih (wd [p] f) B y ε ((hq p).2.1 χ hI) (hq p).1 h0 hn hy (derivBound_wordDeriv_singleton hB p) w hw' x hx
      have t1 : ∀ q : Fin n × Fin n, ‖(((y.inv q.1 p.1 * y.val p.2 q.2 - (1 : Matrix (Fin n) (Fin n) ℝ) q.1 p.1 *
          (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 : ℝ)) : ℂ) * wd w (RealRightTranslate y (wd [q] f)) x‖ ≤ (4 * n + 1) * ε * (A' * B) := fun q => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (coef y ε h0 hn hy p q)
          (hr (wd [q] f) ((hq q).2.1 χ hI) (hq q).1 B y (near y ε h0 hn hy).1 (derivBound_of_le (by omega) (derivBound_wordDeriv_singleton hB q)) w hw' x hx)
          (norm_nonneg _) (by positivity)
      have t3 : ‖∑ q : Fin n × Fin n, (((y.inv q.1 p.1 * y.val p.2 q.2 - (1 : Matrix (Fin n) (Fin n) ℝ) q.1 p.1 *
          (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 : ℝ)) : ℂ) * wd w (RealRightTranslate y (wd [q] f)) x‖ ≤ n * n * ((4 * n + 1) * ε * (A' * B)) :=
        calc _ ≤ ∑ _q : Fin n × Fin n, (4 * n + 1) * ε * (A' * B) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => t1 q)
          _ = _ := by simp
      refine (norm_add_le _ _).trans ?_
      have : 0 ≤ A0 * ε * B := by positivity
      have e : (A0 + n * n * (4 * n + 1) * A' + A1) * ε * B = A0 * ε * B + n * n * ((4 * n + 1) * ε * (A' * B)) + A1 * ε * B := by ring
      rw [e]
      linarith

theorem main : St_r1 → St_r2 → InducedDerivativeBounds → InducedDerivativeTranslateBounds := by
  intro h1 _ h3 n χ N hχ
  obtain ⟨A, _, h⟩ := step (n := n) h1 h3 χ hχ N
  have hp : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  refine ⟨A, 1 / (4 * ((n : ℝ) + 1)), by positivity, fun f B y ε hI hS h0 hε hy hB => ?_⟩
  refine h f B y ε hI hS h0 ?_ (fun a b => by simpa [Real.norm_eq_abs] using hy a b) hB
  rw [le_div_iff₀ hp] at hε
  linarith

end GeneralLinearForms.Proofs₂.WordLengthInduction
