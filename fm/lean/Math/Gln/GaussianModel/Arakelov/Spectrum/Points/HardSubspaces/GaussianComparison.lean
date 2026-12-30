import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.GaussianMeanWidth

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass.HardSubspace₂ Maass.HardSubspace₂.Permutations Finset Function MeasureTheory ProbabilityTheory
variable {K : Lin} [Tensor K] {α ν μ : Type*} [Fintype α] [Fintype ν] [Fintype μ] (Q : Maass.Partition K α) (X : K.Sub Unit) {f c : (ν → ℝ) → α → ℝ}

theorem preserves_comp {e : μ → ν} (h : Injective e) : MeasurePreserving (· ∘ e) (gauss ν) (gauss μ) := by
  refine ⟨by fun_prop, ?_⟩
  have := ((iIndepFun_pi (μ := fun _ : ν => gaussianReal 0 1) (X := fun _ => id) (by fun_prop)).precomp h).map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)
  exact this.trans (congrArg _ (funext fun i => (measurePreserving_eval _ (e i)).map_eq))

theorem preserves_pair {e e' : μ → ν} (h : Injective (Sum.elim e e')) : MeasurePreserving (fun x => (x ∘ e, x ∘ e')) (gauss ν) ((gauss μ).prod (gauss μ)) :=
  (measurePreserving_sumPiEquivProdPi fun _ => gaussianReal 0 1).comp (preserves_comp h)

theorem integral_preserves {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {p : Measure A} {q : Measure B} {φ : A → B} (h : MeasurePreserving φ p q)
    {f : B → ℝ} (m : AEStronglyMeasurable f q) : ∫ x, f (φ x) ∂p = ∫ x, f x ∂q := by
  obtain ⟨k, rfl⟩ := h; exact (integral_map k.aemeasurable m).symm

def peak (c : α → ℝ) : ℝ := ∑ a, c a * grade Q c X a

def meanPeak (y : ν → α → ℝ) : ℝ := ∫ x, peak Q X (charge y x) ∂gauss ν

def ordered (f c : (ν → ℝ) → α → ℝ) : ℝ := ∫ x, ∑ a, f x a * grade Q (c x) X a ∂gauss ν

@[fun_prop] theorem measurable_peak : Measurable (peak Q X) := Finset.measurable_sum _ fun a _ => (measurable_pi_apply a).mul (measurable_grade Q X a)

omit [Fintype α] in
@[fun_prop] theorem measurable_charge (y : ν → α → ℝ) : Measurable (charge y) := by unfold charge; fun_prop

theorem memLp_eval (k : ν) : MemLp (· k) 2 (gauss ν) := (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ k)

omit [Fintype α] in
theorem integrable_charge (y : μ → α → ℝ) (e : μ → ν) (a) : Integrable (fun x => charge y (x ∘ e) a) (gauss ν) :=
  integrable_finsetSum _ fun k _ => ((memLp_eval (e k)).integrable one_le_two).const_mul _

theorem integrable_mul_grade {f : (ν → ℝ) → ℝ} (i : Integrable f (gauss ν)) (m : Measurable c) (a) : Integrable (fun x => f x * grade Q (c x) X a) (gauss ν) :=
  i.mul_bdd ((measurable_grade Q X a).comp m).aestronglyMeasurable (.of_forall fun _ => abs_grade_le Q)

theorem integrable_ordered (i : ∀ a, Integrable (f · a) (gauss ν)) (m : Measurable c) : Integrable (fun x => ∑ a, f x a * grade Q (c x) X a) (gauss ν) :=
  integrable_finsetSum _ fun a _ => integrable_mul_grade Q X (i a) m a

theorem ordered_charge (y : μ → α → ℝ) (e : μ → ν) (m : Measurable c) :
    ordered Q X (fun x => charge y (x ∘ e)) c = ∑ k, ∑ a, y k a * ∫ x, x (e k) * grade Q (c x) X a ∂gauss ν := by
  rw [ordered, sum_comm, integral_finsetSum _ fun a _ => integrable_mul_grade Q X (integrable_charge y e a) m a]
  simp only [charge, dotProduct, sum_mul, mul_assoc, ← integral_const_mul]
  exact sum_congr rfl fun a _ => integral_finsetSum _ fun k _ => (integrable_mul_grade Q X ((memLp_eval (e k)).integrable one_le_two) m a).const_mul _

theorem ordered_self (y : μ → α → ℝ) {e : μ → ν} (i : Injective e) : ordered Q X (fun x => charge y (x ∘ e)) (fun x => charge y (x ∘ e)) = meanPeak Q X y :=
  integral_preserves (preserves_comp i) ((measurable_peak Q X).comp (measurable_charge y)).aestronglyMeasurable

theorem ordered_le (y : μ → α → ℝ) {e : μ → ν} (i : Injective e) (m : Measurable c) : ordered Q X (fun x => charge y (x ∘ e)) c ≤ meanPeak Q X y :=
  (integral_mono (integrable_ordered Q X (integrable_charge y e) m) (integrable_ordered Q X (integrable_charge y e) (by fun_prop))
    fun _ => sum_mul_grade_le ..).trans (ordered_self Q X y i).le

theorem meanPeak_nonneg (y : ν → α → ℝ) : 0 ≤ meanPeak Q X y :=
  le_trans (by rw [ordered_charge Q X y id measurable_const]; simp [integral_mul_const, integral_eval_gauss]) (ordered_le (c := fun _ => 0) Q X y injective_id measurable_const)

theorem sum_tilt (y : ν → α → ℝ) : ∑ k, tilt Q y X k = meanPeak Q X y := (ordered_charge Q X y id (measurable_charge y)).symm

theorem meanPeak_le {y : ν → α → ℝ} {z : μ → α → ℝ} {s : ℝ} (h : ∀ a b, s ^ 2 * ∑ k, (z k a - z k b) ^ 2 ≤ ∑ k, (y k a - y k b) ^ 2) :
    s * meanPeak Q X z ≤ 2 * meanPeak Q X y + 2 := by
  classical
  let Y : μ ⊕ ν ⊕ α → α → ℝ := Sum.elim (fun k a => s * z k a) (Sum.elim y fun b a => if a = b then 1 else 0)
  have a : s * meanPeak Q X z ≤ meanPeak Q X Y := by
    refine le_of_eq_of_le ?_ (ordered_le (c := fun x => charge z (x ∘ Sum.inl)) Q X Y injective_id (by fun_prop))
    have this (k : ν ⊕ α) a : ∫ x, x (.inr k) * grade Q (charge z (x ∘ Sum.inl)) X a ∂gauss (μ ⊕ _) = 0 := by
      simpa using integral_dot_mul_eq_zero (v := Pi.single (Sum.inr k) 1) (φ := fun x => grade Q (charge z (x ∘ Sum.inl)) X a) (by simp [comp_def])
    rw [← ordered_self Q X z (Sum.inl_injective (β := ν ⊕ α)), ordered_charge _ _ _ _ (by fun_prop), ordered_charge _ _ _ _ (by fun_prop), Fintype.sum_sum_type]
    simp only [id, this, mul_zero, sum_const_zero, add_zero, Y, Sum.elim_inl, mul_sum, mul_assoc]
  have b : ∑ k, 2 * tilt Q Y X (.inl k) ≤ ∑ k, 2 * tilt Q Y X (.inr (.inl k)) := by
    obtain ⟨w, p, e⟩ := exists_weights Q Y X (z := fun b => .inr (.inr b)) fun _ _ => rfl
    simp only [e]; rw [sum_comm, sum_comm (γ := ν)]; refine sum_le_sum fun a _ => ?_
    rw [sum_comm, sum_comm (γ := ν)]; refine sum_le_sum fun b _ => ?_
    obtain rfl | n := eq_or_ne a b; · simp
    simpa only [Y, Sum.elim_inl, Sum.elim_inr, ← mul_sub, mul_pow, ← mul_sum] using mul_le_mul_of_nonneg_left (h a b) (p a b n)
  have c : ∑ k, tilt Q Y X (.inr (.inl k)) ≤ meanPeak Q X y :=
    (ordered_charge Q X y _ (measurable_charge Y)).ge.trans (ordered_le Q X y (Sum.inr_injective.comp Sum.inl_injective) (measurable_charge Y))
  have d : ∑ a, tilt Q Y X (.inr (.inr a)) ≤ ∑ a, 2 * rk (Q a) := sum_le_sum fun a _ =>
    le_of_eq_of_le (by rw [tilt]; generalize charge Y = c; simp [Y]) (integral_eval_mul_le (.inr (.inr a)) (measurable_graded Q Y X a) fun _ => abs_grade_le Q)
  simp only [← sum_tilt Q X Y, Fintype.sum_sum_type, ← mul_sum, Q.sum_rk] at a b d; linarith

theorem exists_spread : ∃ θ > (0 : ℝ), ∀ R n : ℕ, 2 * R ^ 2 ≤ Real.exp (θ * n) → ∃ bad : (Fin R × Fin n → ℝ) → ℝ, Integrable bad (gauss _) ∧
    ∫ x, bad x ∂gauss _ ≤ 1 / 2 ∧ ∀ x, 0 ≤ bad x ∧ (bad x ≤ 1 → ∀ i j, i ≠ j → θ * n ≤ ∑ k, (x (i, k) - x (j, k)) ^ 2) := by
  let γ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have i : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 - p.2) ^ 2)) γ := .of_bound (by fun_prop) 1 (by simp [sq_nonneg])
  have p : 0 < ∫ p, 1 - Real.exp (-(p.1 - p.2) ^ 2) ∂γ :=
    integral_pos_of_integrable_nonneg_nonzero (x := (1, 0)) (by fun_prop) (by fun_prop) (fun _ => by simp [sq_nonneg]) (by simp [sub_eq_zero, eq_comm (a := (1 : ℝ))])
  simp only [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul] at p
  obtain ⟨θ, p, l⟩ : ∃ θ > 0, ∫ p, Real.exp (-(p.1 - p.2) ^ 2) ∂γ ≤ Real.exp (-(2 * θ)) := ⟨_, half_pos p, le_trans (by linarith) (Real.add_one_le_exp _)⟩
  refine ⟨θ, p, fun R n h => ?_⟩
  let f (p : Fin R × Fin R) (x : Fin R × Fin n → ℝ) := Real.exp (θ * n - ∑ k, (x (p.1, k) - x (p.2, k)) ^ 2)
  have i p (_ : p ∈ univ.offDiag) : Integrable (f p) (gauss _) := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (.exp (θ * n)) (.of_forall fun x => by simp [f]; positivity)
  refine ⟨_, integrable_finsetSum _ i, ?_, fun x => ⟨by positivity, fun b i j e => ?_⟩⟩
  · rw [integral_finsetSum _ i]; refine (sum_le_card_nsmul _ _ (Real.exp (θ * n))⁻¹ fun p m => ?_).trans ?_
    · have a := integral_preserves (((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) _ _).symm _).comp
        (preserves_pair (e := (p.1, ·)) (e' := (p.2, ·)) (by rintro (a | a) (b | b) <;> grind)))
        (f := fun x => ∏ k, Real.exp (-((x k).1 - (x k).2) ^ 2)) (Continuous.aestronglyMeasurable (by fun_prop))
      rw [integral_fintype_prod_eq_pow fun p : ℝ × ℝ => Real.exp (-(p.1 - p.2) ^ 2)] at a
      simp only [f, sub_eq_add_neg (θ * n), Real.exp_add, integral_const_mul, ← sum_neg_distrib, Real.exp_sum]
      refine (mul_le_mul_of_nonneg_left (a.trans_le (pow_le_pow_left₀ (by positivity) l _)) (by positivity)).trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg, Fintype.card_fin]; ring_nf
    have : (#(univ : Finset (Fin R)).offDiag : ℝ) ≤ R ^ 2 := mod_cast (card_le_univ _).trans (by simp [sq])
    rw [nsmul_eq_mul, mul_inv_le_iff₀ (by positivity)]; linarith
  simpa [f] using (single_le_sum (f := (f · x)) (a := (i, j)) (fun _ _ => by positivity) (by simpa)).trans b

def paired {R n : ℕ} (ξ : Bool × Fin R × Fin n → ℝ) (π : Equiv.Perm (Fin R)) : ℝ := ∑ i, ∑ k, ξ (false, i, k) * ξ (true, π i, k)

theorem integrable_peak {R n : ℕ} (π : α → Equiv.Perm (Fin R)) (s : ℝ) : Integrable (fun ξ => peak Q X fun a => s * paired (n := n) ξ (π a)) (gauss _) :=
  integrable_ordered Q X (fun _ => (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (memLp_eval _).integrable_mul (memLp_eval _)).const_mul s)
    (by unfold paired; fun_prop)

theorem integral_paired {R n : ℕ} (π : α → Equiv.Perm (Fin R)) (s : ℝ) :
    let m (x : Fin R × Fin n → ℝ) := meanPeak Q X fun (k : Fin R × Fin n) a => s * x (π a k.1, k.2)
    Integrable m (gauss _) ∧ ∫ ξ, peak Q X (fun a => s * paired (n := n) ξ (π a)) ∂gauss _ = ∫ x, m x ∂gauss _ := by
  let f (x : (Fin R × Fin n → ℝ) × (Fin R × Fin n → ℝ)) := peak Q X (charge (fun k a => s * x.1 (π a k.1, k.2)) x.2)
  have m : Measurable f := (measurable_peak Q X).comp (by unfold charge dotProduct; fun_prop)
  have p := preserves_pair (μ := Fin R × Fin n) (e := (true, ·)) (e' := (false, ·)) (by rintro (a | a) (b | b) <;> simp)
  have e (ξ : Bool × _ → ℝ) : peak Q X (fun a => s * paired ξ (π a)) = f (ξ ∘ (true, ·), ξ ∘ (false, ·)) :=
    congrArg _ (funext fun a => by simp only [paired, charge, dotProduct, Fintype.sum_prod_type, mul_sum, comp_apply, mul_assoc, mul_comm (ξ (false, _))])
  have i := (p.integrable_comp m.aestronglyMeasurable).1 ((integrable_peak Q X π s).congr (.of_forall e))
  exact ⟨i.integral_prod_left, by simp only [e]; exact (integral_preserves p i.1).trans (integral_prod f i)⟩

theorem exists_le_paired : ∃ θ > (0 : ℝ), ∀ {α μ : Type} [Fintype α] [Fintype μ] (Q : Maass.Partition K α) (X) {R n : ℕ} (π : α → Equiv.Perm (Fin R)) {z : μ → α → ℝ},
    2 * R ^ 2 ≤ Real.exp (θ * n) → (∀ a b, ∑ k, (z k a - z k b) ^ 2 ≤ 2 * #{i | π a i ≠ π b i}) →
      ∀ s, s * √(θ * n / 2) * meanPeak Q X z ≤ 4 * ∫ ξ, peak Q X (fun a => s * paired (n := n) ξ (π a)) ∂gauss _ + 2 := by
  obtain ⟨θ, p, h⟩ := exists_spread
  refine ⟨θ, p, fun Q X R n π z l d s => ?_⟩
  obtain ⟨bad, i, half, h⟩ := h R n l
  obtain ⟨j, e⟩ := integral_paired (n := n) Q X π s
  let M := max (s * √(θ * n / 2) * meanPeak Q X z - 2) 0
  have M0 : 0 ≤ M := le_max_right ..
  have := integral_mono (f := fun x => M * (1 - bad x)) (by fun_prop) (j.const_mul 2) fun x => by
    obtain o | o := le_total 1 (bad x)
    · exact (mul_nonpos_of_nonneg_of_nonpos M0 (by simpa)).trans (mul_nonneg zero_le_two (meanPeak_nonneg ..))
    refine (mul_le_of_le_one_right M0 (by simpa using (h x).1)).trans (max_le (sub_le_iff_le_add.2 (meanPeak_le Q X fun a b => ?_))
      (mul_nonneg zero_le_two (meanPeak_nonneg ..)))
    have := (card_nsmul_le_sum {i | π a i ≠ π b i} _ _ fun i m => (h x).2 o _ _ (mem_filter.1 m).2).trans (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    simp only [← mul_sub, mul_pow, ← mul_sum, Fintype.sum_prod_type]
    grw [← this, d, Real.sq_sqrt (by positivity), nsmul_eq_mul]; exact le_of_eq (by ring)
  simp only [integral_const_mul, integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul] at this
  rw [e]; nlinarith [show _ ≤ M from le_max_left ..]

end GaussianFoundations.Points.Hardness
