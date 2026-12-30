import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.GaussianBall

noncomputable section

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Entry Tests.Flat Set Filter MeasureTheory Real WithLp
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n : ℕ} {w r : ℝ} {g : Label n} {H q q' : Matrix (Fin n) (Fin n) ℝ}

theorem near_of_peak {f f' : ℝ → ℝ} {s : Set ℝ} {K : ℝ} (L : ℝ) (hs : MeasurableSet s) (i : IntegrableOn f s) (m : Measurable f') (k : 0 ≤ K)
    (l : ∀ x ∈ s, |f x - f' x| ≤ K * exp (-|x - L| / 2)) : IntegrableOn f' s ∧ |(∫ x in s, f x) - ∫ x in s, f' x| ≤ 4 * K := by
  obtain ⟨a, b⟩ := (hasTotal_peak two_pos L).mul K
  simp only [mul_zero, zero_mul, sub_zero] at a b
  have le := ae_restrict_of_forall_mem (μ := volume) hs l
  have i' : IntegrableOn f' s := (i.sub (a.integrableOn.mono' (i.1.sub m.aestronglyMeasurable) le)).congr_fun (fun _ _ => by simp) hs
  refine ⟨i', ?_⟩
  rw [← integral_sub i i']
  exact (norm_integral_le_of_norm_le (f := fun x => f x - f' x) a.integrableOn le).trans ((setIntegral_le_integral a (.of_forall fun _ => by dsimp; positivity)).trans (by linarith))

theorem integral_fall {f : ℝ → ℝ} {a K Z : ℝ} (m : Measurable f) (p : 0 < a) (k : 0 ≤ K) (small : ∀ x, |f x - Z| ≤ K * (exp x * a))
    (large : ∀ x, |f x| * (exp x * a) ≤ K) : IntegrableOn f (Ioi 0) ∧ |Z * max (-log a) 0 - ∫ x in Ioi 0, f x| ≤ 4 * K := by
  have := near_of_peak (f := (Iic (-log a)).indicator fun _ => Z) (-log a) (measurableSet_Ioi (a := 0))
    ((integrableOn_indicator_iff measurableSet_Iic).2 (by rw [inter_comm, Ioi_inter_Iic]; simp)) m k fun x _ => by
      obtain l | l := le_or_gt x (-log a)
      · grw [indicator_of_mem (mem_Iic.2 l), abs_sub_comm, small]; gcongr
        rw [← exp_log p, ← exp_add, log_exp, abs_of_nonpos (by linarith)]; gcongr; linarith
      · grw [indicator_of_notMem (notMem_Iic.2 l), zero_sub, abs_neg, (le_mul_inv_iff₀ (by positivity)).2 (large x)]; gcongr
        rw [← exp_log p, ← exp_add, ← Real.exp_neg, log_exp, abs_of_pos (by linarith)]; gcongr; linarith
  simpa [setIntegral_indicator, Iic_inter_Ioi, mul_comm Z] using this

def ageOf (q : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℤ) : ℝ := ∫ x in Ioi 0, bell q (exp x • int t)

def stayOf (H q q' : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℤ) : ℝ := ∫ x in Ioi 0, frequencyWeight₂ H q q' (exp x • int l)

@[simp] theorem ageOf_zero : ageOf q 0 = 0 := by simp [ageOf, Measure.real]

theorem ageOf_near (h : q.PosSemidef) {t} (p : 0 < int t ⬝ᵥ q *ᵥ int t) : 0 < ageOf q t ∧ |max (-log √(int t ⬝ᵥ q *ᵥ int t)) 0 - ageOf q t| ≤ 32 := by
  obtain ⟨R, e, -⟩ := exists_sqrt h
  have s x : exp x * √(int t ⬝ᵥ q *ᵥ int t) = ‖R (exp x • int t)‖ := by simp [e, norm_smul]
  obtain ⟨i, l⟩ := integral_fall (f := fun x => bell q (exp x • int t)) (K := 8) (Z := 1) (by fun_prop) (sqrt_pos.2 p) (by simp)
    (fun x => by rw [s, bell, e]; simpa using exp_sub_le (R (exp x • int t)) 0) fun x => by
      have := mul_exp_le ‖R (exp x • int t)‖
      rw [abs_norm] at this
      rw [s, bell, e, abs_exp]; linarith
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by simp⟩
  exact ⟨integral_exp_pos i, by rw [one_mul] at l; exact l.trans (by norm_num)⟩

@[fun_prop] theorem measurable_parameter_integrand : Measurable (frequencyWeight₂ H q q') :=
  (StronglyMeasurable.integral_prod_right' (f := fun x : (Fin n → ℝ) × Euc (Fin n) => bell q' ((x.2.ofLp + x.1) ᵥ* H))
    (Continuous.stronglyMeasurable (by fun_prop))).measurable

theorem frequencyWeight_neg (h : q.PosSemidef) (h' : q'.PosSemidef) (k) : frequencyWeight₂ H q q' (-k) = frequencyWeight₂ H q q' k := by
  simpa using (integral_bell_cos (H := H) h h' (-k) 0).symm.trans (Eq.trans (by simp) (integral_bell_cos (H := H) h h' k 0))

theorem norm_vecMul_le (d : n * dist g std ≤ 8⁻¹) (inv : ∀ v, comb g (H *ᵥ v) = v) (k : Fin n → ℝ) : ‖k ᵥ* H‖ ≤ n * (‖k‖ * 2) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    refine (norm_sum_le_of_le .univ (f := fun i => k i * H i j) (n := fun _ => ‖k‖ * 2) fun i _ => norm_mul_le_of_le (norm_le_pi_norm k i) ?_).trans (by simp)
    have a := (norm_comb d (H *ᵥ Pi.single j 1)).1
    rw [inv, Pi.norm_single, norm_one] at a
    simpa using (norm_le_pi_norm (H *ᵥ Pi.single j 1) i).trans (c := 2) (by linarith)

variable (n) in
theorem exists_stay : ∃ C ≥ (0 : ℝ), ∀ {g : Label n} {H q q' : Matrix (Fin n) (Fin n) ℝ}, n * dist g std ≤ 8⁻¹ → (∀ v, comb g (H *ᵥ v) = v) → q.PosSemidef →
    q'.PosSemidef → |frequencyWeight₂ H q q' 0 - 1| ≤ C * (√q.trace * √q'.trace) ∧ (√q.trace * √q'.trace ≤ 1 → ∀ l, 0 < (int l ᵥ* H) ⬝ᵥ q' *ᵥ (int l ᵥ* H) →
      |frequencyWeight₂ H q q' 0 * max (-log √((int l ᵥ* H) ⬝ᵥ q' *ᵥ (int l ᵥ* H))) 0 - stayOf H q q' l| ≤ 4 * (8 + C)) := by
  obtain ⟨C, p, mom⟩ := exists_moment n 1
  refine ⟨8 * (n * (n * 2) * C), by positivity, fun {g H q q'} d inv h h' => ?_⟩
  obtain ⟨R, e, lR⟩ := exists_sqrt h'
  have lH := norm_vecMul_le d inv
  have lη (η : Euc (Fin n)) : ‖R (η.ofLp ᵥ* H)‖ ≤ n * (n * 2) * √q'.trace * ‖η‖ ^ 1 := by grw [lR, lH, norm_ofLp_le]; linarith
  have mean {f : Euc (Fin n) → ℝ} {A B : ℝ} (b : 0 ≤ B) (l : ∀ η, |f η| ≤ A + B * ‖R (η.ofLp ᵥ* H)‖) :
      |∫ η, f η ∂gauss q| ≤ A + B * (n * (n * 2) * C) * (√q.trace * √q'.trace) := by
    have i := ((integrable_norm_pow q 1).const_mul (n * (n * 2) * √q'.trace)).const_mul B
    refine (norm_integral_le_of_norm_le (f := f) ((integrable_const A).add i) (.of_forall fun η => (l η).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lη η) b)))).trans ?_
    grw [integral_add' (integrable_const A) i, integral_const_mul, integral_const_mul, mom h]
    simp; linarith
  have i k : Integrable (fun η => bell q' ((η.ofLp + k) ᵥ* H)) (gauss q) := integrable_of_abs_le (by fun_prop) fun _ => abs_le_of_mem (bell_mem h' _)
  refine ⟨?_, fun one l pos => ?_⟩
  · have := mean (f := fun η => bell q' ((η.ofLp + 0) ᵥ* H) - 1) (A := 0) (B := 8) (by simp) fun η => by simpa [bell, e] using exp_sub_le (R (η.ofLp ᵥ* H)) 0
    rw [integral_sub (i 0) (integrable_const _)] at this
    simpa [frequencyWeight₂] using this
  have s x : exp x * √((int l ᵥ* H) ⬝ᵥ q' *ᵥ (int l ᵥ* H)) = ‖R ((exp x • int l) ᵥ* H)‖ := by simp [e, norm_smul, smul_vecMul]
  have c₀ : 0 ≤ n * (n * 2) * C := by positivity
  refine (integral_fall (by fun_prop) (sqrt_pos.2 pos) (by positivity) (fun x => ?_) fun x => ?_).2 <;> rw [s] <;> generalize exp x • int l = k
  · rw [frequencyWeight₂, frequencyWeight₂, ← integral_sub (i _) (i _)]
    refine (mean (A := 8 * ‖R (k ᵥ* H)‖) le_rfl fun η => ?_).trans (by nlinarith [norm_nonneg (R (k ᵥ* H))])
    grw [bell, bell, e, e, exp_sub_le]; simp [add_vecMul]
  · rw [← abs_norm, ← abs_mul, frequencyWeight₂, ← integral_mul_const]
    refine (mean (A := 1) zero_le_one fun η => ?_).trans (by nlinarith)
    have a := mul_exp_le ‖R ((η.ofLp + k) ᵥ* H)‖
    have b : ‖R (k ᵥ* H)‖ ≤ ‖R ((η.ofLp + k) ᵥ* H)‖ + ‖R (η.ofLp ᵥ* H)‖ := by rw [add_vecMul, map_add]; exact norm_le_add_norm_add' ..
    obtain ⟨m, m'⟩ := bell_mem h' ((η.ofLp + k) ᵥ* H)
    rw [abs_norm, ← e, ← bell] at a
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (R (η.ofLp ᵥ* H))]

variable (n) in
theorem exists_total : ∃ C ≥ (0 : ℝ), ∀ {w r T u} {g : Label n} {H q q'}, Fine w g → (∀ v, comb g (H *ᵥ v) = v) → q.PosSemidef → q'.PosSemidef → √q.trace ≤ r →
    √√q'.trace ≤ r → HasTotal (fun x => level w g q q' x 0 - level w g q q' x u) (1 - β w (-u)) T →
    IntegrableOn (fun x => frozen w g H q q' x 0 - frozen w g H q q' x u) (Ioi 0) ∧
      |T + teeth w g (ageOf q) u - ∫ x in Ioi 0, frozen w g H q q' x 0 - frozen w g H q q' x u| ≤ (1 + ‖u‖) / √w * (C * r) := by
  obtain ⟨C, p, early⟩ := exists_early n
  refine ⟨8 * (C + 16 * n), by positivity, fun {w r T u g H q q'} F inv h h' l l' ⟨i, tot⟩ => ?_⟩
  have r₀ := (sqrt_nonneg _).trans l
  have hw := F.pos
  have m u : Measurable (frozen w g H q q' · u) := (StronglyMeasurable.integral_prod_right' (f := fun x : ℝ × Euc (Fin n) =>
    bell q (H *ᵥ x.2.ofLp) * teeth w g 1 (u - exp x.1 • x.2.ofLp)) (Continuous.stronglyMeasurable (by have := F.continuous_teeth 1; fun_prop))).measurable
  obtain ⟨i₁, e₁⟩ := near_of_peak (K := 2 * (16 * n * r * ((1 + ‖u‖) / √w))) 0 (measurableSet_Ioi (a := 0)) i.integrableOn ((m 0).sub (m u)) (by positivity)
    fun x (k : 0 < x) => by
      have a v (k' : ‖v‖ ≤ ‖u‖) : |level w g q q' x v - frozen w g H q q' x v| ≤ 16 * n * r * ((1 + ‖u‖) / √w) * exp (-|x - 0| / 2) := by
        grw [F.late inv h, l, k']; gcongr
        exacts [le_div_self (by positivity) (by positivity) (sqrt_le_one.2 (by linarith [F.le])), by rw [sub_zero, abs_of_pos k]; linarith]
      have a₁ := abs_le.1 (a 0 (by simp))
      have a₂ := abs_le.1 (a u le_rfl)
      simp only [indicator_of_notMem (notMem_Iic.2 k), Pi.sub_apply]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := F.exists_tooth u
  have et a : teeth w g a u = a t * β w (comb g (int t) - u) := tsum_eq_single t fun k ne => by simp [ht k ne]
  have e₂ := (near_of_peak (K := 2 * (C * r * ((1 + ‖u‖) / √w))) (f' := fun x => β w (-u) - bell q (exp (-x) • int t) * β w (comb g (int t) - u)) 0
    (measurableSet_Iic (a := 0)) i.integrableOn (by fun_prop) (by positivity) fun x (k : x ≤ 0) => by
      have a v := abs_le.1 ((early F h h' x v).trans (c := C * r * ((1 + ‖u‖) / √w) * exp (-|x - 0| / 2)) (by
        grw [l', sub_zero, abs_of_nonpos k, neg_neg, ← mul_one_div]; gcongr; simp))
      have a₁ := a 0
      have a₂ := a u
      rw [F.teeth_zero, show bell q (exp (-x) • int 0) = 1 by simp [bell]] at a₁
      rw [et] at a₂
      simp only [indicator_of_mem (mem_Iic.2 k), Pi.one_apply]
      exact abs_le.2 ⟨by linarith, by linarith⟩).2
  have : ∫ x in Iic 0, β w (-u) - bell q (exp (-x) • int t) * β w (comb g (int t) - u) = -teeth w g (ageOf q) u := by
    obtain rfl | z := eq_or_ne t 0
    · simp [et, bell]
    rw [show β w (-u) = 0 by simpa using ht 0 z.symm, integral_comp_neg_Iic 0 fun x => 0 - bell q (exp x • int t) * _]
    simp [integral_neg, integral_mul_const, et, ageOf]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) i.integrableOn i.integrableOn] at tot
  rw [this] at e₂
  simp only [abs_le, Pi.sub_apply] at e₁ e₂
  exact ⟨i₁, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem hasSum_integral {X ι : Type} [MeasurableSpace X] [Countable ι] {μ : Measure X} {F : ι → X → ℝ} {f : X → ℝ} (m : ∀ l, Measurable (F l))
    (p : ∀ l x, 0 ≤ F l x) (s : ∀ x, HasSum (F · x) (f x)) (i : Integrable f μ) : HasSum (fun l => ∫ x, F l x ∂μ) (∫ x, f x ∂μ) :=
  hasSum_integral_of_dominated_convergence F (fun l => (m l).aestronglyMeasurable) (fun l => .of_forall fun x => (norm_of_nonneg (p l x)).le)
    (.of_forall fun x => (s x).summable) (by simpa only [(s _).tsum_eq]) (.of_forall s)

end FormsAsCovers.Infinity.Deep
