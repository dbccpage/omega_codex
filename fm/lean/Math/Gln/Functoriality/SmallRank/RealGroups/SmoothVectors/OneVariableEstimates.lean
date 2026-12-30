import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open AutomorphicComparison
theorem hasDerivAt_exp_neg_mul {F G : ℝ → ℂ} {r : ℝ} (h : ∀ t, HasDerivAt F (G t + r * F t) t) (t) :
    HasDerivAt (fun t => (Real.exp (-r * t) : ℂ) * F t) (Real.exp (-r * t) * G t) t := by
  have := (((hasDerivAt_id t).const_mul (-r)).exp.ofReal_comp).mul (h t)
  refine this.congr_deriv ?_
  simp; ring
theorem norm_le_of_linear_ode {F G : ℝ → ℂ} {r s t M : ℝ} (h : ∀ t, HasDerivAt F (G t + r * F t) t) (rs : r ≤ s) (ht : 0 ≤ t)
    (b : ∀ x ∈ Set.Icc 0 t, ‖G x‖ ≤ M * Real.exp (s * x)) : ‖F t‖ ≤ Real.exp (s * t) * (‖F 0‖ + M * t) := by
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (b 0 ⟨le_rfl, ht⟩)
  have := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * Real.exp ((s - r) * t))
    (fun x _ => (hasDerivAt_exp_neg_mul h x).hasDerivWithinAt) (fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (b x hx) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      gcongr; nlinarith [hx.2]) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have e := (norm_sub_norm_le _ _).trans this
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_zero, Real.exp_zero, one_mul, sub_zero,
    abs_of_nonneg ht, abs_one] at e
  have e1 : Real.exp (r * t) ≤ Real.exp (s * t) := by gcongr
  calc ‖F t‖ = Real.exp (r * t) * (Real.exp (-r * t) * ‖F t‖) := by rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (r * t) * (‖F 0‖ + M * Real.exp ((s - r) * t) * t) := by gcongr; linarith
    _ = Real.exp (r * t) * ‖F 0‖ + Real.exp (s * t) * (M * t) := by
      rw [show s * t = r * t + (s - r) * t by ring, Real.exp_add]; ring
    _ ≤ _ := by rw [mul_add]; gcongr
theorem norm_le_of_linear_ode_of_tendsto_zero {F G : ℝ → ℂ} {r γ t M : ℝ} (h : ∀ t, HasDerivAt F (G t + r * F t) t) (r0 : 0 ≤ r) (hγ : 0 < γ)
    (l : Tendsto F atTop (𝓝 0)) (b : ∀ x, t ≤ x → ‖G x‖ ≤ M * Real.exp (-γ * (x - t))) : ‖F t‖ ≤ M / γ := by
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (b t le_rfl)
  have k : ∀ x, t ≤ x → ‖(Real.exp (-r * x) : ℂ) * F x - Real.exp (-r * t) * F t‖ ≤ Real.exp (-r * t) * (M / γ) :=
    fun x hx => by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t) (b := x)
      (f := fun x => (Real.exp (-r * x) : ℂ) * F x - Real.exp (-r * t) * F t) (f' := fun x => Real.exp (-r * x) * G x)
      (fun y _ => ((hasDerivAt_exp_neg_mul h y).sub_const _).continuousAt.continuousWithinAt)
      (fun y _ => ((hasDerivAt_exp_neg_mul h y).sub_const _).hasDerivWithinAt)
      (B := fun y => Real.exp (-r * t) * (M / γ) * (1 - Real.exp (-γ * (y - t))))
      (B' := fun y => Real.exp (-r * t) * (M * Real.exp (-γ * (y - t)))) (by simp) (fun y => by
        refine (((((hasDerivAt_id y).sub_const t).const_mul (-γ)).exp.const_sub 1).const_mul _).congr_deriv ?_
        simp; field_simp) (fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hy.1])) (b y hy.1) (norm_nonneg _) (Real.exp_pos _).le)
      ⟨hx, le_rfl⟩
    exact this.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-γ * (x - t))]))
  have l2 : Tendsto (fun x => (Real.exp (-r * x) : ℂ) * F x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 l)
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
  have := le_of_tendsto (l2.sub_const _).norm ((eventually_ge_atTop t).mono k)
  rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  exact le_of_mul_le_mul_left this (Real.exp_pos _)
theorem pow_le_exp (q : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ K, 0 ≤ K ∧ ∀ x, 0 ≤ x → (1 + x) ^ q ≤ K * Real.exp (γ * x) := by
  refine ⟨q.factorial * Real.exp γ / γ ^ q, by positivity, fun x hx => ?_⟩
  have := Real.pow_div_factorial_le_exp (γ * (1 + x)) (by positivity) q
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, Real.exp_add, mul_one] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith
variable {n : ℕ}
def ex (H : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then H ⟨m, h⟩ else 0
def al (i : Fin n) (H : Fin n → ℝ) : ℝ := ex H i - ex H (i + 1)
def om (i : Fin n) : Fin n → ℝ := fun j => if j ≤ i then 1 else 0
theorem ex_val (H : Fin n → ℝ) (i : Fin n) : ex H i = H i := by simp [ex]
theorem simpleRoot_add_smul_coweight (j i : Fin n) (H : Fin n → ℝ) (t : ℝ) : al j (H + t • om i) = al j H + if j = i then t else 0 := by
  have := i.2
  simp only [al, ex, j.2, dif_pos, om, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.le_def, Fin.ext_iff]
  split_ifs <;> first | omega | ring
theorem sum_simpleRoot_smul_coweight (H : Fin n → ℝ) : ∑ i, al i H • om i = H := by
  funext j
  have : ∀ m, ∑ i ∈ range m, (if (j : ℕ) ≤ i then ex H i - ex H (i + 1) else 0) = if j ≤ m then ex H j - ex H m else 0 :=
    fun m => by
    induction m with
    | zero => simp +contextual
    | succ m ih =>
      rw [sum_range_succ, ih]; split_ifs
      · ring
      · omega
      · rw [show (j : ℕ) = m + 1 by omega]; simp
      · simp
  have e := this n
  rw [← Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) ≤ i then ex H i - ex H (i + 1) else 0), if_pos j.2.le, ex_val] at e
  simpa [al, om, ex] using e
theorem cham_om (i : Fin n) : InPositiveChamber (om i) :=
  ⟨fun a b h => by simp only [om]; split_ifs with p q <;> first | exact absurd (h.trans p) q | simp,
    fun a => by simp only [om]; split_ifs <;> simp⟩
theorem cham_iff_al_nonneg {H : Fin n → ℝ} : InPositiveChamber H ↔ ∀ i, 0 ≤ al i H := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · simp only [al, ex, i.2, dif_pos]; split_ifs with q
    · exact sub_nonneg.2 (h.1 (Fin.le_def.2 (by simp)))
    · simpa using h.2 i
  · rw [← sum_simpleRoot_smul_coweight H]
    exact ⟨fun a b l => by
      simp only [Finset.sum_apply]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((cham_om i).1 l) (h i),
      fun a => by simp only [Finset.sum_apply]; exact sum_nonneg fun i _ => mul_nonneg (h i) ((cham_om i).2 a)⟩
theorem cham_add_smul_om {H : Fin n → ℝ} (h : InPositiveChamber H) (i : Fin n) {t : ℝ} (ht : -al i H ≤ t) : InPositiveChamber (H + t • om i) :=
  cham_iff_al_nonneg.2 fun j => by
    have := cham_iff_al_nonneg.1 h j
    rw [simpleRoot_add_smul_coweight]; split_ifs with e
    · subst e; linarith
    · linarith
theorem simpleRoot_le_sub_of_chamber {H : Fin n → ℝ} (h : InPositiveChamber H) (i : Fin n) {a b : Fin n} (ha : a ≤ i) (hb : ¬b ≤ i) : al i H ≤ H a - H b := by
  have : (i : ℕ) + 1 < n := by have := b.2; rw [Fin.le_def] at hb; omega
  simp only [al, ex, i.2, this, dif_pos]
  have a1 := h.1 ha
  have a2 := h.1 (show (⟨i + 1, this⟩ : Fin n) ≤ b by rw [Fin.le_def] at hb ⊢; simp only; omega)
  linarith
theorem al_le_apply_of_cham {H : Fin n → ℝ} (h : InPositiveChamber H) (i : Fin n) {a : Fin n} (ha : a ≤ i) : al i H ≤ H a := by
  have := h.1 ha
  simp only [al, ex, i.2, dif_pos]; split_ifs with q
  · linarith [h.2 ⟨_, q⟩]
  · linarith
theorem norm_fundamentalCoweight_le_one (i : Fin n) : ‖om i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
  simp only [om]; split_ifs <;> simp
theorem norm_mono {H : Fin n → ℝ} (h : InPositiveChamber H) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : ‖H‖ ≤ ‖H + t • om i‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    have := mul_nonneg ht ((cham_om i).2 j)
    have := h.2 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg this]; exact le_trans (by linarith) (le_abs_self _)
theorem sort_ex (lam : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ) (i : Fin n)
    (h : ∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j) < 0) : ∃ (p' : Equiv.Perm (Fin n)) (e' : Fin n → ℤˣ),
    (∀ k, ∑ j ∈ Iic k, ((e' j : ℤ) : ℝ) * lam (p' j) < 0) ∧
      ∑ j ∈ Iic i, ((e' j : ℤ) : ℝ) * lam (p' j) = ∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j) := by
  classical
  let e1 : Fin n → ℤˣ := fun j => if j ≤ i then e j else -1
  let x : Fin n → ℝ := fun j => ((e1 j : ℤ) : ℝ) * lam (p j)
  let g : Fin n → ℕ := fun j => if j ≤ i then if x j < 0 then 0 else 1 else 2
  let s := Tuple.sort g
  have m : Monotone (g ∘ s) := Tuple.monotone_sort g
  have g1 : ∀ j, g j ≤ 1 ↔ j ≤ i := fun j => by simp only [g]; split_ifs <;> simp [*]
  have T : (Iic i).map s.symm.toEmbedding = Iic i := by
    have lo : IsLowerSet (((Iic i).map s.symm.toEmbedding : Finset _) : Set (Fin n)) := fun a b l ha => by
      simp only [mem_coe, mem_map_equiv, Equiv.symm_symm, mem_Iic, ← g1] at ha ⊢
      exact (m l).trans ha
    rcases lo.total (t := ((Iic i : Finset _) : Set (Fin n))) (by rw [coe_Iic]; exact isLowerSet_Iic i) with q | q
    · exact eq_of_subset_of_card_le q (by simp)
    · exact (eq_of_subset_of_card_le q (by simp)).symm
  have T' : ∀ j, s j ≤ i ↔ j ≤ i := fun j => by simpa using Finset.ext_iff.1 T j
  have e2 : ∑ j ∈ Iic i, x (s j) = ∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j) := by
    conv_lhs => rw [← T, sum_map]
    exact sum_congr rfl fun j hj => by simp [x, e1, mem_Iic.1 hj]
  refine ⟨p * s, fun j => e1 (s j), fun k => ?_, e2⟩
  show ∑ j ∈ Iic k, x (s j) < 0
  rw [← e2] at h
  by_cases k1 : k ≤ i
  · by_cases k2 : x (s k) < 0
    · refine sum_neg (fun j hj => ?_) ⟨k, by simp⟩
      have := m (mem_Iic.1 hj)
      simp only [Function.comp, g, (T' k).2 k1, k2, if_true] at this
      split_ifs at this <;> first | assumption | omega
    · refine (sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 k1) fun j hj hj' => ?_).trans_lt h
      have := m (le_of_not_ge (mt mem_Iic.2 hj'))
      simp only [Function.comp, g, (T' k).2 k1, (T' j).2 (mem_Iic.1 hj), k2, if_true, if_false] at this
      split_ifs at this with q; · omega
      exact not_lt.1 q
  · refine (sum_le_sum_of_subset_of_nonpos' (Iic_subset_Iic.2 (le_of_not_ge k1)) fun j _ hj' => ?_).trans_lt h
    simp [x, e1, mt (T' j).1 (mt mem_Iic.2 hj')]
end LocalHarmonicAnalysis.Hs
end
end
section
namespace LocalHarmonicAnalysis
def CuspidalExponentsSmall : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)), 0 < n → π.Unitary → SymmetricPowerDeduction.Loc.Small (π.par x)
end LocalHarmonicAnalysis
end
section
namespace LocalHarmonicAnalysis.Ja
open AutomorphicRepresentationsGL SymplecticTransfer
open AutomorphicComparison (Rp GLv)
def R1 : Prop := ∀ (x : WeilDeligneTheory.Pt) (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), SC σ → ∀ (n : ℕ) (β : Blocks n) (e : ∀ i, β.B i ≃ Fin m),
  β.r = 2 → ¬ IrrFn (AutomorphicComparison.ParabolicInducedSpace β (fun i => (reidx (e i) σ).tw (rhoB β.r i)) 0)
end LocalHarmonicAnalysis.Ja
end
