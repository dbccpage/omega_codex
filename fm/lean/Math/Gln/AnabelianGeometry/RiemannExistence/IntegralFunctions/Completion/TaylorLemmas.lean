import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Regularity.RestrictionToLines

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Metric

theorem completion_lemma13 {n : ℕ} (c : Fin n → ℂ) (R : ℝ) (hR : 0 ≤ R) (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c (fun _ => R) θ i - c i‖ = R := by
  simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

theorem completion_lemma2 {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) :
    Continuous (torusMap c R) := by
  unfold torusMap
  exact continuous_pi fun i => continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)))

theorem completion_lemma12 {n : ℕ} (H : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hH : ContinuousOn H {ζ | ∀ i, ‖ζ i - c i‖ = R}) : TorusIntegrable H c (fun _ => R) := by
  have hc : Continuous (fun θ => H (torusMap c (fun _ => R) θ)) :=
    hH.comp_continuous (completion_lemma2 c _) (fun θ i => completion_lemma13 c R hR θ i)
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

theorem completion_lemma14 {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) (c : Fin n → ℂ)
    (R : Fin n → ℝ) (hf : ∀ j ∈ s, TorusIntegrable (f j) c R) :
    (∯ x in T(c, R), ∑ j ∈ s, f j x) = ∑ j ∈ s, ∯ x in T(c, R), f j x := by
  unfold torusIntegral
  simp only [Finset.smul_sum]
  exact integral_finsetSum s (fun j hj => (hf j hj).function_integrable)

theorem completion_lemma9 {n : ℕ} (c w : Fin n → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i, ‖w i - c i‖ ≤ R) : w ∈ closedBall c R := by
  rw [mem_closedBall, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hR).2 h

theorem completion_lemma5 {n : ℕ} (c w : Fin n → ℂ) (R : ℝ) (hw : w ∈ ball c R) (i : Fin n) :
    ‖w i - c i‖ < R := by
  rw [mem_ball, dist_eq_norm] at hw
  exact lt_of_le_of_lt (norm_le_pi_norm (w - c) i) hw

theorem completion_lemma4 {n : ℕ} (c w : Fin n → ℂ) (R : ℝ) (hw : w ∈ closedBall c R) (i : Fin n) :
    ‖w i - c i‖ ≤ R := by
  rw [mem_closedBall, dist_eq_norm] at hw
  exact le_trans (norm_le_pi_norm (w - c) i) hw

theorem completion_lemma8 {n : ℕ} (c w : Fin n → ℂ) (R : ℝ) (hR : 0 < R)
    (h : ∀ i, ‖w i - c i‖ < R) : w ∈ ball c R := by
  rw [mem_ball, dist_eq_norm]
  exact (pi_norm_lt_iff hR).2 h

theorem cauchy_completion_lemma1 : ∀ (n : ℕ) (g : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (R : ℝ), 0 < R →
    ContinuousOn g (closedBall c R) →
    (∀ ζ ∈ closedBall c R, ∀ i, DifferentiableAt ℂ (fun z => g (Function.update ζ i z)) (ζ i)) →
    ∀ w ∈ ball c R, (∯ ζ in T(c, fun _ => R), (∏ i, (ζ i - w i)⁻¹) * g ζ)
      = (2 * Real.pi * Complex.I) ^ n * g w
  | 0, g, c, R, _, _, _, w, _ => by
    rw [torusIntegral_dim0, Subsingleton.elim w c]; simp
  | n + 1, g, c, R, hR, hg, hd, w, hw => by
    have hint : TorusIntegrable (fun ζ => (∏ i, (ζ i - w i)⁻¹) * g ζ) c (fun _ => R) := by
      refine completion_lemma12 _ c R hR.le ?_
      refine ContinuousOn.mul ?_ (hg.mono fun ζ hζ => completion_lemma9 c ζ R hR.le fun i => le_of_eq (hζ i))
      refine continuousOn_finsetProd _ fun i _ => ?_
      refine ((continuous_apply i).sub continuous_const).continuousOn.inv₀ fun ζ hζ => ?_
      intro h0
      have h1 := completion_lemma5 c w R hw i
      have h2 : ζ i = w i := sub_eq_zero.1 h0
      have h3 := hζ i
      rw [h2] at h3
      linarith
    rw [torusIntegral_succAbove hint 0]
    simp only [Fin.succAbove_zero, Fin.insertNth_zero']
    set w' : Fin n → ℂ := fun j => w j.succ with hw'
    set c' : Fin n → ℂ := fun j => c j.succ with hc'
    have hw'b : w' ∈ ball c' R := completion_lemma8 c' w' R hR fun j => completion_lemma5 c w R hw j.succ
    have hcons : ∀ x, ‖x - c 0‖ ≤ R → ∀ y ∈ closedBall c' R, (Fin.cons x y : Fin (n + 1) → ℂ) ∈ closedBall c R := by
      intro x hx y hy
      refine completion_lemma9 c _ R hR.le fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using completion_lemma4 c' y R hy j
    have hinner : ∀ x ∈ sphere (c 0) R,
        (∯ y in T((c ∘ Fin.succ), ((fun _ => R) ∘ Fin.succ)),
          (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i)⁻¹) * g (Fin.cons x y))
        = (x - w 0)⁻¹ * ((2 * Real.pi * Complex.I) ^ n * g (Fin.cons x w')) := by
      intro x hx
      have hx' : ‖x - c 0‖ ≤ R := le_of_eq (mem_sphere_iff_norm.1 hx)
      have hfun : (fun y : Fin n → ℂ => (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i)⁻¹) * g (Fin.cons x y))
          = fun y => (x - w 0)⁻¹ * ((∏ j, (y j - w' j)⁻¹) * g (Fin.cons x y)) := by
        funext y
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hw']
        ring
      rw [hfun, torusIntegral_const_mul]
      congr 1
      have hcc : Continuous (fun y : Fin n → ℂ => (Fin.cons x y : Fin (n + 1) → ℂ)) :=
        continuous_const.finCons continuous_id
      have hIH := cauchy_completion_lemma1 n (fun y => g (Fin.cons x y)) c' R hR
        (hg.comp hcc.continuousOn (fun y hy => hcons x hx' y hy))
        (by
          intro ζ hζ i
          have := hd (Fin.cons x ζ) (hcons x hx' ζ hζ) i.succ
          simp only [Fin.cons_succ] at this
          simpa only [Fin.cons_update] using this)
        w' hw'b
      exact hIH
    rw [circleIntegral.integral_congr hR.le hinner]
    have hdc : DiffContOnCl ℂ (fun x => (2 * Real.pi * Complex.I) ^ n * g (Fin.cons x w')) (ball (c 0) R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hR.ne']
      intro x hx
      have hx' : ‖x - c 0‖ ≤ R := by rw [mem_closedBall, dist_eq_norm] at hx; exact hx
      have := hd (Fin.cons x w') (hcons x hx' w' (ball_subset_closedBall hw'b)) 0
      simp only [Fin.cons_zero, Fin.update_cons_zero] at this
      exact (this.const_mul _).differentiableWithinAt
    have hw0 : w 0 ∈ ball (c 0) R := by
      rw [mem_ball, dist_eq_norm]; exact completion_lemma5 c w R hw 0
    have hC := hdc.circleIntegral_sub_inv_smul hw0
    simp only [smul_eq_mul] at hC
    rw [hC]
    have hcw : (Fin.cons (w 0) w' : Fin (n + 1) → ℂ) = w := Fin.cons_self_tail w
    rw [hcw, pow_succ]
    ring

theorem completion_lemma10 : ∀ (n : ℕ) (a b : Fin n → ℂ) (B E : ℝ), 1 ≤ B → 0 ≤ E →
    (∀ i, ‖a i‖ ≤ B) → (∀ i, ‖b i‖ ≤ B) → (∀ i, ‖a i - b i‖ ≤ E) →
    ‖∏ i, a i - ∏ i, b i‖ ≤ n * B ^ n * E
  | 0, a, b, B, E, _, _, _, _, _ => by simp
  | n + 1, a, b, B, E, hB, hE, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hIH := completion_lemma10 n (fun i => a i.succ) (fun i => b i.succ) B E hB hE
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hab i.succ)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hBp : ‖∏ i : Fin n, b i.succ‖ ≤ B ^ n := by
      rw [norm_prod]
      calc ∏ i : Fin n, ‖b i.succ‖ ≤ ∏ _i : Fin n, B :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i.succ)
        _ = B ^ n := by simp
    have hpow : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ hB (Nat.le_succ n)
    have e : a 0 * ∏ i : Fin n, a i.succ - b 0 * ∏ i : Fin n, b i.succ
        = a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ) + (a 0 - b 0) * ∏ i : Fin n, b i.succ := by ring
    rw [e]
    have h1 : ‖a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)‖ ≤ B * (n * B ^ n * E) := by
      rw [norm_mul]; exact mul_le_mul (ha 0) hIH (norm_nonneg _) hB0
    have h2 : ‖(a 0 - b 0) * ∏ i : Fin n, b i.succ‖ ≤ E * B ^ n := by
      rw [norm_mul]; exact mul_le_mul (hab 0) hBp (norm_nonneg _) hE
    have h3 : E * B ^ n ≤ E * B ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hE
    calc _ ≤ ‖a 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)‖ + ‖(a 0 - b 0) * ∏ i : Fin n, b i.succ‖ :=
          norm_add_le _ _
      _ ≤ B * (n * B ^ n * E) + E * B ^ (n + 1) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * B ^ (n + 1) * E := by push_cast; ring

theorem completion_lemma6 (u v : ℂ) (hv : v ≠ 0) (huv : v - u ≠ 0) (N : ℕ) :
    (v - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹ = (u / v) ^ N * (v - u)⁻¹ := by
  have hq : u / v ≠ 1 := by
    intro h
    apply huv
    rw [div_eq_one_iff_eq hv] at h
    rw [h, sub_self]
  have hs : ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹ = v⁻¹ * ∑ k ∈ Finset.range N, (u / v) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, pow_succ]
    field_simp
  rw [hs, geom_sum_eq hq]
  have hq1 : u / v - 1 ≠ 0 := sub_ne_zero.2 hq
  have e1 : u / v - 1 = -(v - u) / v := by field_simp; ring
  rw [e1]
  field_simp
  ring

theorem completion_lemma3 (u v : ℂ) (R t : ℝ) (N : ℕ) (hR : 0 < R) (hv : ‖v‖ = R) (hu : ‖u‖ ≤ t)
    (ht : t < R / 2) (ht0 : 0 ≤ t) :
    ‖(v - u)⁻¹‖ ≤ max (4 / R) 1 ∧ ‖∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹‖ ≤ max (4 / R) 1 ∧
      ‖(v - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹‖ ≤ (t / R) ^ N * (2 / R) := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; linarith
  have hvu : R / 2 ≤ ‖v - u‖ := by have := norm_sub_norm_le v u; linarith
  have hvu0 : v - u ≠ 0 := by intro h; rw [h, norm_zero] at hvu; linarith
  have ha : ‖(v - u)⁻¹‖ ≤ 2 / R := by
    rw [norm_inv]
    calc ‖v - u‖⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by linarith) hvu
      _ = 2 / R := by rw [inv_div]
  have htR : t / R ≤ 1 := (div_le_one hR).2 (by linarith)
  have hq : (t / R) ^ N ≤ 1 := pow_le_one₀ (div_nonneg ht0 hR.le) htR
  have huR : ‖u‖ / R ≤ t / R := by gcongr
  have hdiff : ‖(v - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹‖ ≤ (t / R) ^ N * (2 / R) := by
    rw [completion_lemma6 u v hv0 hvu0 N, norm_mul, norm_pow, norm_div, hv]
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) huR N) ha (norm_nonneg _)
      (pow_nonneg (div_nonneg ht0 hR.le) _)
  have h2R : 0 ≤ 2 / R := by positivity
  have h4 : 2 / R ≤ max (4 / R) 1 := le_trans (by gcongr; norm_num) (le_max_left _ _)
  refine ⟨ha.trans h4, ?_, hdiff⟩
  have hb := norm_sub_le ((v - u)⁻¹) ((v - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹)
  rw [sub_sub_cancel] at hb
  have h5 : (t / R) ^ N * (2 / R) ≤ 2 / R := by
    calc (t / R) ^ N * (2 / R) ≤ 1 * (2 / R) := mul_le_mul_of_nonneg_right hq h2R
      _ = 2 / R := one_mul _
  calc _ ≤ ‖(v - u)⁻¹‖ + ‖(v - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k * (v ^ (k + 1))⁻¹‖ := hb
    _ ≤ 2 / R + 2 / R := by linarith
    _ = 4 / R := by ring
    _ ≤ max (4 / R) 1 := le_max_left _ _

theorem taylor_completion_lemma11 {n : ℕ} (g : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : ContinuousOn g (closedBall c R))
    (hd : ∀ ζ ∈ closedBall c R, ∀ i, DifferentiableAt ℂ (fun z => g (Function.update ζ i z)) (ζ i))
    (N : ℕ) : ∃ P : MvPolynomial (Fin n) ℂ, ∃ C : ℝ,
      ∀ w ∈ ball c (R / 2), ‖g w - MvPolynomial.eval w P‖ ≤ C * ‖w - c‖ ^ N := by
  classical
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c (mem_closedBall_self hR.le))
  set S : Set (Fin n → ℂ) := {ζ | ∀ i, ‖ζ i - c i‖ = R} with hS
  have hSb : ∀ ζ ∈ S, ζ ∈ closedBall c R := fun ζ hζ =>
    completion_lemma9 c ζ R hR.le fun i => le_of_eq (hζ i)
  have hgS : ContinuousOn g S := hg.mono hSb
  have hκ0 : (2 * Real.pi * Complex.I : ℂ) ^ n ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  set κ : ℂ := ((2 * Real.pi * Complex.I : ℂ) ^ n)⁻¹ with hκ
  set A : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.range N) with hA
  set Bd : ℝ := max (4 / R) 1 with hBd
  have hcS : ∀ ζ ∈ S, ∀ i, ζ i - c i ≠ 0 := by
    intro ζ hζ i h0
    have := hζ i
    rw [h0, norm_zero] at this
    exact hR.ne this
  let Bα : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun α ζ => (∏ i, ((ζ i - c i) ^ (α i + 1))⁻¹) * g ζ
  have hBint : ∀ α, TorusIntegrable (Bα α) c (fun _ => R) := by
    intro α
    refine completion_lemma12 _ c R hR.le (ContinuousOn.mul ?_ hgS)
    refine continuousOn_finsetProd _ fun i _ => ?_
    exact (((continuous_apply i).sub continuous_const).pow _).continuousOn.inv₀
      fun ζ hζ => pow_ne_zero _ (hcS ζ hζ i)
  let coef : (Fin n → ℕ) → ℂ := fun α => κ * ∯ ζ in T(c, fun _ => R), Bα α ζ
  refine ⟨∑ α ∈ A, MvPolynomial.C (coef α) * ∏ i, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ (α i),
    ‖κ‖ * ((2 * Real.pi) ^ n * ∏ _i : Fin n, |R|) * ((n : ℝ) * Bd ^ n * ((1 / R) ^ N * (2 / R)) * M), ?_⟩
  intro w hw
  have hwR : w ∈ ball c R := ball_subset_ball (by linarith) hw
  have hwc : ‖w - c‖ < R / 2 := by rw [mem_ball, dist_eq_norm] at hw; exact hw
  have hu : ∀ i, ‖w i - c i‖ ≤ ‖w - c‖ := fun i => norm_le_pi_norm (w - c) i
  have hev : MvPolynomial.eval w (∑ α ∈ A, MvPolynomial.C (coef α) *
      ∏ i, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ (α i))
      = ∑ α ∈ A, coef α * ∏ i, (w i - c i) ^ (α i) := by
    simp [map_sum, map_prod]
  have hwS : ∀ ζ ∈ S, ∀ i, ζ i - w i ≠ 0 := by
    intro ζ hζ i h0
    have h1 := completion_lemma5 c w R hwR i
    have h2 : ζ i = w i := sub_eq_zero.1 h0
    have h3 := hζ i
    rw [h2] at h3
    linarith
  set K : (Fin n → ℂ) → ℂ := fun ζ => (∏ i, (ζ i - w i)⁻¹) * g ζ with hK
  set Tf : (Fin n → ℂ) → ℂ := fun ζ =>
    (∏ i, ∑ k ∈ Finset.range N, (w i - c i) ^ k * ((ζ i - c i) ^ (k + 1))⁻¹) * g ζ with hTf
  have hKint : TorusIntegrable K c (fun _ => R) := by
    refine completion_lemma12 _ c R hR.le (ContinuousOn.mul ?_ hgS)
    refine continuousOn_finsetProd _ fun i _ => ?_
    exact ((continuous_apply i).sub continuous_const).continuousOn.inv₀ fun ζ hζ => hwS ζ hζ i
  have hTint : TorusIntegrable Tf c (fun _ => R) := by
    refine completion_lemma12 _ c R hR.le (ContinuousOn.mul ?_ hgS)
    refine continuousOn_finsetProd _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_
    exact continuousOn_const.mul ((((continuous_apply i).sub continuous_const).pow _).continuousOn.inv₀
      fun ζ hζ => pow_ne_zero _ (hcS ζ hζ i))
  have hTsum : ∀ ζ, Tf ζ = ∑ α ∈ A, (∏ i, (w i - c i) ^ (α i)) * Bα α ζ := by
    intro ζ
    simp only [hTf, Bα, hA]
    rw [Finset.prod_univ_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hTint_eq : (∯ ζ in T(c, fun _ => R), Tf ζ)
      = ∑ α ∈ A, (∏ i, (w i - c i) ^ (α i)) * ∯ ζ in T(c, fun _ => R), Bα α ζ := by
    rw [show Tf = fun ζ => ∑ α ∈ A, (∏ i, (w i - c i) ^ (α i)) * Bα α ζ from funext hTsum]
    rw [completion_lemma14]
    · exact Finset.sum_congr rfl fun α _ => torusIntegral_const_mul _ _ _ _
    · intro α _
      exact Integrable.const_mul (hBint α) _
  have hgw : g w = κ * ∯ ζ in T(c, fun _ => R), K ζ := by
    rw [hK, cauchy_completion_lemma1 n g c R hR hg hd w hwR, hκ, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  have hPw : MvPolynomial.eval w (∑ α ∈ A, MvPolynomial.C (coef α) *
      ∏ i, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ (α i)) = κ * ∯ ζ in T(c, fun _ => R), Tf ζ := by
    rw [hev, hTint_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [coef]
    ring
  rw [hgw, hPw, ← mul_sub, ← torusIntegral_sub hKint hTint, norm_mul]
  have hbound : ∀ θ : Fin n → ℝ, ‖K (torusMap c (fun _ => R) θ) - Tf (torusMap c (fun _ => R) θ)‖
      ≤ (n : ℝ) * Bd ^ n * ((‖w - c‖ / R) ^ N * (2 / R)) * M := by
    intro θ
    have hζ := completion_lemma13 c R hR.le θ
    have hζb : torusMap c (fun _ => R) θ ∈ closedBall c R := hSb _ hζ
    simp only [hK, hTf]
    rw [← sub_mul, norm_mul]
    refine mul_le_mul ?_ (hM _ hζb) (norm_nonneg _) (by positivity)
    have hcb := fun i => completion_lemma3 (w i - c i) (torusMap c (fun _ => R) θ i - c i) R ‖w - c‖ N hR
      (hζ i) (hu i) hwc (norm_nonneg _)
    have e : ∀ i, torusMap c (fun _ => R) θ i - w i
        = (torusMap c (fun _ => R) θ i - c i) - (w i - c i) := fun i => by ring
    refine completion_lemma10 n _ _ Bd _ (le_max_right _ _) (by positivity) (fun i => ?_) (fun i => (hcb i).2.1)
      (fun i => ?_)
    · rw [e i]; exact (hcb i).1
    · rw [e i]; exact (hcb i).2.2
  refine le_trans (mul_le_mul_of_nonneg_left (norm_torusIntegral_le_of_norm_le_const hbound) (norm_nonneg _))
    (le_of_eq ?_)
  simp only [div_pow, one_div]
  ring

theorem completion_lemma7 {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (d N : ℕ) (a : Fin d → MvPolynomial (Fin n) ℂ)
    (g : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (hV : IsOpen V) (hg : ContinuousOn g V)
    (hh : ∀ w ∈ V, MvPolynomial.eval w h ≠ 0)
    (hroot : ∀ w ∈ V, g w ^ d + ∑ i : Fin d,
      (MvPolynomial.eval w (a i) / MvPolynomial.eval w h ^ N) * g w ^ (i : ℕ) = 0) :
    ∀ ζ ∈ V, ∀ i, DifferentiableAt ℂ (fun z => g (Function.update ζ i z)) (ζ i) := by
  classical
  intro t ht i
  have hLc : Continuous (fun z : ℂ => Function.update t i z) := continuous_const.update i continuous_id
  set U : Set ℂ := (fun z : ℂ => Function.update t i z) ⁻¹' V with hU
  have hUo : IsOpen U := hV.preimage hLc
  have hz0 : t i ∈ U := by
    show Function.update t i (t i) ∈ V
    rw [Function.update_eq_self]; exact ht
  let φ : Fin n → Polynomial ℂ := fun k => if k = i then Polynomial.X else Polynomial.C (t k)
  have hρ : ∀ (G : MvPolynomial (Fin n) ℂ) (z : ℂ),
      (MvPolynomial.aeval φ G).eval z = MvPolynomial.eval (Function.update t i z) G := by
    intro G z
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hfun : (fun k => Polynomial.aeval z (φ k)) = Function.update t i z := by
      funext k
      simp only [φ, Function.update_apply]
      split_ifs <;> simp
    rw [hfun]; rfl
  let e : ℂ → ℂ := fun z => MvPolynomial.eval (Function.update t i z) (h ^ N)
  let f1 : ℂ → ℂ := fun z => e z * g (Function.update t i z)
  let bq : Fin d → MvPolynomial (Fin n) ℂ := fun j => a j * (h ^ N) ^ (d - 1 - (j : ℕ))
  let q : Fin d → Polynomial ℂ := fun j => MvPolynomial.aeval φ (bq j)
  have hroot1 : ∀ z ∈ U, f1 z ^ d + ∑ j : Fin d, (q j).eval z * f1 z ^ (j : ℕ) = 0 := by
    intro z hz
    have hw : MvPolynomial.eval (Function.update t i z) h ≠ 0 := hh _ hz
    have hr := hroot _ hz
    simp only [q, hρ]
    set w := Function.update t i z
    set e0 := MvPolynomial.eval w (h ^ N) with he0
    have he0' : MvPolynomial.eval w h ^ N = e0 := by rw [he0, map_pow]
    rw [he0'] at hr
    have he0ne : e0 ≠ 0 := by rw [← he0']; exact pow_ne_zero _ hw
    set x := g w
    show (e0 * x) ^ d + ∑ j : Fin d, MvPolynomial.eval w (bq j) * (e0 * x) ^ (j : ℕ) = 0
    calc (e0 * x) ^ d + ∑ j : Fin d, MvPolynomial.eval w (bq j) * (e0 * x) ^ (j : ℕ)
        = e0 ^ d * (x ^ d + ∑ j : Fin d, MvPolynomial.eval w (a j) / e0 * x ^ (j : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := j.2
          have hpow : e0 ^ d = e0 ^ (d - 1 - (j : ℕ)) * e0 ^ (j : ℕ) * e0 := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          simp only [bq, map_mul, map_pow]
          rw [he0', hpow]
          field_simp
          try ring
      _ = 0 := by rw [hr, mul_zero]
  set P : Polynomial (Polynomial ℂ) := Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (q j) * Polynomial.X ^ (j : ℕ)
    with hPdef
  have hPm : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hPev : ∀ z x, (P.map (Polynomial.evalRingHom z)).eval x
      = x ^ d + ∑ j : Fin d, (q j).eval z * x ^ (j : ℕ) := by
    intro z x
    simp [hPdef, Polynomial.eval_finsetSum, Polynomial.map_sum]
  obtain ⟨Q, A, B, r, k, T, hr, hBez, hk⟩ := exists_bezout_derivative_of_monic _ P hPm rfl
  have hQroot : ∀ z ∈ U, (Q.map (Polynomial.evalRingHom z)).eval (f1 z) = 0 := by
    intro z hz
    have := congrArg (fun R : Polynomial (Polynomial ℂ) => (R.map (Polynomial.evalRingHom z)).eval (f1 z)) hk
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, hPev,
      hroot1 z hz, zero_mul] at this
    exact (pow_eq_zero_iff'.1 this).1
  have hec : Continuous e := (MvPolynomial.continuous_eval _).comp hLc
  have hf1c : ∀ z ∈ U, ContinuousAt f1 z := by
    intro z hz
    exact hec.continuousAt.mul ((hg.continuousAt (hV.mem_nhds hz)).comp hLc.continuousAt)
  have hdiff : ∀ z ∈ U, r.eval z ≠ 0 → DifferentiableAt ℂ f1 z := fun z hz hrz =>
    differentiableAt_of_continuous_root Q A B r hBez f1 z U (hUo.mem_nhds hz) (hf1c z hz) hQroot hrz
  set z0 := t i with hz0def
  have hfinE : ((↑(r.roots.toFinset.erase z0) : Set ℂ)).Finite := Finset.finite_toSet _
  have hnot : z0 ∉ ((↑(r.roots.toFinset.erase z0) : Set ℂ)) := by simp
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.1 (hfinE.isClosed.isOpen_compl.mem_nhds hnot)
  obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hz0)
  have hρpos : 0 < min δ ε := lt_min hδ hε
  have hdiffs : DifferentiableOn ℂ f1 (ball z0 (min δ ε) \ {z0}) := by
    intro z hz
    have hzU : z ∈ U := hballε (ball_subset_ball (min_le_right _ _) hz.1)
    have hzE := hballδ (ball_subset_ball (min_le_left _ _) hz.1)
    refine (hdiff z hzU fun h0 => hzE ?_).differentiableWithinAt
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_singleton_iff]
    exact ⟨(Polynomial.mem_roots hr).2 h0, hz.2⟩
  have hf1on := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds z0 hρpos)).1 ⟨hdiffs, hf1c z0 hz0⟩
  have hf1d : DifferentiableAt ℂ f1 z0 := hf1on.differentiableAt (ball_mem_nhds z0 hρpos)
  have hed : DifferentiableAt ℂ e z0 := by
    have : e = fun z => (MvPolynomial.aeval φ (h ^ N)).eval z := funext fun z => (hρ _ z).symm
    rw [this]; exact Polynomial.differentiableAt _
  have hez : ∀ z ∈ U, e z ≠ 0 := by
    intro z hz
    show MvPolynomial.eval (Function.update t i z) (h ^ N) ≠ 0
    rw [map_pow]; exact pow_ne_zero _ (hh _ hz)
  refine (hf1d.div hed (hez z0 hz0)).congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hz0] with z hz
  show g (Function.update t i z) = e z * g (Function.update t i z) / e z
  field_simp [hez z hz]

end NonPolarizableAndCovers

end
