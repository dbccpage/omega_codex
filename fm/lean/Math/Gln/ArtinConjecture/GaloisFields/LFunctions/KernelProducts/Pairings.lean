import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.DoubledLines
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD : ℝ} {h : ℕ} {ψ : Fin h → Option B.Form}

def dd (W : TowerWithFamilies B) (ψ : Fin h → Option B.Form) : Option (Fin h) → B.P → ℂ
  | none => W.φ
  | some a => st (off W.S (dt B (ψ a)))

def bT (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (p : B.P) : ℝ :=
  2 * ∑ o, ‖sh (dd W ψ o) (W.ι i / 2 : ℝ) p‖

structure Good (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (u : ℂ)
    (F : ArtinGalois.A9.LineParameters h → B.P → ℂ) : Prop where
  cont : ∀ p, Continuous fun t => F t p
  le : ∀ t p, ‖F t p‖ ≤ bT W i ψ p
  mem : ∀ p, (fun t => F t p) ∈ Spn (GradedExponentials W i h u) (Real.log (nm p))

theorem cpow_le (E : Env W c i e₂ N KD) (p : B.P) {z : ℂ} (hz : W.ι i ≤ z.re) :
    ‖(nm p : ℂ) ^ (-z)‖ ≤ (nm p : ℝ) ^ (-(W.ι i / 2)) := by
  have h2 : (1 : ℝ) ≤ nm p := by
    have := two_le_placeNorm₂ E.hM E.hB p
    exact_mod_cast (by omega : 1 ≤ nm p)
  rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast h2)]
  exact Real.rpow_le_rpow_of_exponent_le h2 (by simp only [Complex.neg_re]; linarith [E.hι])

theorem good_phi (E : Env W c i e₂ N KD) (u : ℂ) : Good W i ψ u (ArtinGalois.A9.Θφ W i u) := by
  have hM := E.hM
  have hB := E.hB
  refine ⟨fun p => ?_, fun t p => ?_, fun p => ?_⟩
  · simp only [ArtinGalois.A9.Θφ, Pi.sub_apply, sh, cpow_exp hM hB, ArtinGalois.A9.lυ, ArtinGalois.A9.lα]
    fun_prop
  · simp only [ArtinGalois.A9.Θφ, sh_sh hM hB, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have e : ∀ z : ℂ, W.ι i ≤ z.re → ‖sh W.φ z p‖ ≤ ‖sh W.φ (W.ι i / 2 : ℝ) p‖ := fun z hz => by
      simp only [sh, norm_mul]
      refine mul_le_mul_of_nonneg_left ((cpow_le E p hz).trans_eq ?_) (norm_nonneg _)
      rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_placeNorm₂ hM hB p; omega)]
      simp
    have h1 := e (u + ArtinGalois.A9.lυ W i u t) (by simp [ArtinGalois.A9.lυ])
    have h2 := e (u + ArtinGalois.A9.lυ W i u t + ArtinGalois.A9.lα W i t) (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lα]; linarith [E.hι])
    have h3 : ‖sh W.φ (W.ι i / 2 : ℝ) p‖ ≤ ∑ o, ‖sh (dd W ψ o) (W.ι i / 2 : ℝ) p‖ :=
      Finset.single_le_sum (f := fun o => ‖sh (dd W ψ o) (W.ι i / 2 : ℝ) p‖) (fun o _ => norm_nonneg _)
        (Finset.mem_univ none)
    rw [bT]; linarith
  · set l := Real.log (nm p) with hl
    have e : (fun t => ArtinGalois.A9.Θφ W i u t p) =
        (W.φ p * exp (-(u * l))) • (el W i (h := h) u l 0 0 - el W i u l 0 l) := by
      funext t
      simp only [ArtinGalois.A9.Θφ, Pi.smul_apply, Pi.sub_apply, sh, cpow_exp hM hB, ← hl]
      simp only [el, smul_eq_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, Pi.zero_apply,
        Finset.sum_const_zero, mul_one, add_mul, neg_add, Complex.exp_add]
      ring
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_) <;> exact el_mem_span_gradedExponentials (fun _ => le_rfl) (by simp)

theorem good_psi (E : Env W c i e₂ N KD) (u : ℂ) : Good W i ψ u (ArtinGalois.A9.Θψ W i ψ u) := by
  have hM := E.hM
  have hB := E.hB
  refine ⟨fun p => ?_, fun t p => ?_, fun p => ?_⟩
  · simp only [ArtinGalois.A9.Θψ, Pi.sub_apply, sh, ArtinGalois.A9.az, Finset.sum_apply, cpow_exp hM hB, ArtinGalois.A9.lυ, ArtinGalois.A9.lz,
      ArtinGalois.A9.lα]
    fun_prop
  · have e : ArtinGalois.A9.Θψ W i ψ u t p = ∑ a, (sh (dd W ψ (some a)) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t)) p -
        sh (dd W ψ (some a)) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t) + ArtinGalois.A9.lα W i t) p) := by
      simp only [ArtinGalois.A9.Θψ, ArtinGalois.A9.az, Pi.sub_apply, sh, Finset.sum_apply, dd, Finset.sum_mul,
        ← Finset.sum_sub_distrib, cpow_exp hM hB]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [sub_mul, add_mul, neg_add, neg_sub, neg_neg, neg_mul, Complex.exp_add, Complex.exp_sub,
        Complex.exp_neg]
      ring
    have b : ∀ (d : B.P → ℂ) (z : ℂ), W.ι i ≤ z.re → ‖sh d z p‖ ≤ ‖sh d (W.ι i / 2 : ℝ) p‖ := fun d z hz => by
      simp only [sh, norm_mul]
      refine mul_le_mul_of_nonneg_left ((cpow_le E p hz).trans_eq ?_) (norm_nonneg _)
      rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_placeNorm₂ hM hB p; omega)]
      simp
    rw [e, bT, Fintype.sum_option, mul_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sub_le _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (b _ _ (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz]; linarith))
      (b _ _ (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz, ArtinGalois.A9.lα]; linarith [E.hι]))
  · have h1 := (theta_mem ψ E u p).1
    have h2 := (good_phi (ψ := ψ) E u).mem p
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    funext t
    simp

theorem good_sum (E : Env W c i e₂ N KD) (u : ℂ) :
    Good W i ψ u (fun t => ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) := by
  refine ⟨fun p => ((good_phi (ψ := ψ) E u).cont p).add ((good_psi (ψ := ψ) E u).cont p), fun t p => ?_,
    fun p => (theta_mem ψ E u p).1⟩
  have hM := E.hM
  have hB := E.hB
  have b : ∀ (d : B.P → ℂ) (z : ℂ), W.ι i ≤ z.re → ‖sh d z p‖ ≤ ‖sh d (W.ι i / 2 : ℝ) p‖ := fun d z hz => by
    simp only [sh, norm_mul]
    refine mul_le_mul_of_nonneg_left ((cpow_le E p hz).trans_eq ?_) (norm_nonneg _)
    rw [Complex.norm_natCast_cpow_of_pos (by have := two_le_placeNorm₂ hM hB p; omega)]
    simp
  have e : ArtinGalois.A9.Θψ W i ψ u t p = ∑ a, (sh (dd W ψ (some a)) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t)) p -
      sh (dd W ψ (some a)) (ArtinGalois.A9.lz W i t a - (u + ArtinGalois.A9.lυ W i u t) + ArtinGalois.A9.lα W i t) p) := by
    simp only [ArtinGalois.A9.Θψ, ArtinGalois.A9.az, Pi.sub_apply, sh, Finset.sum_apply, dd, Finset.sum_mul,
      ← Finset.sum_sub_distrib, cpow_exp hM hB]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sub_mul, add_mul, neg_add, neg_sub, neg_neg, neg_mul, Complex.exp_add, Complex.exp_sub,
      Complex.exp_neg]
    ring
  rw [Pi.add_apply, bT, Fintype.sum_option, mul_add, e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [ArtinGalois.A9.Θφ, sh_sh hM hB, Pi.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b _ _ (by simp [ArtinGalois.A9.lυ]))
      (b _ _ (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lα]; linarith [E.hι])))
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sub_le _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (b _ _ (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz]; linarith))
      (b _ _ (by simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lz, ArtinGalois.A9.lα]; linarith [E.hι]))

theorem summable_bT_sq_and_tsum_le (E : Env W c i e₂ N KD) (hN : 1 ≤ N) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) {L₀ : ℝ}
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a →
      (Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧ nsq (sh a (W.ι i / 2 : ℝ)) ≤ L₀) :
    Summable (fun p => bT W i ψ p ^ 2) ∧ ∑' p, bT W i ψ p ^ 2 ≤ 4 * ((h : ℝ) + 1) ^ 2 * L₀ := by
  have ht : ∀ o, ArtinGalois.A6.Tame W c i N (dd W ψ o) := fun o => by
    cases o with
    | none => exact tame_T1 E hN (Or.inl rfl)
    | some a => exact tame_T1 E hN (T1_st E.hM E.hW (hd a))
  set g : B.P → ℝ := fun p => 4 * ((h : ℝ) + 1) * ∑ o, ‖sh (dd W ψ o) (W.ι i / 2 : ℝ) p‖ ^ 2 with hg
  have hle : ∀ p, bT W i ψ p ^ 2 ≤ g p := fun p => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin h))))
      (f := fun o => ‖sh (dd W ψ o) (W.ι i / 2 : ℝ) p‖)
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at this
    simp only [bT, hg, mul_pow]
    nlinarith
  have hgs : Summable g := (summable_sum fun o _ => (hS _ (ht o)).1).mul_left _
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg _) hle hgs
  refine ⟨hs, (hs.tsum_le_tsum hle hgs).trans ?_⟩
  rw [hg, tsum_mul_left, Summable.tsum_finsetSum fun o _ => (hS _ (ht o)).1]
  calc _ ≤ 4 * ((h : ℝ) + 1) * ∑ _o : Option (Fin h), L₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => (hS _ (ht o)).2) (by positivity)
    _ = _ := by simp; ring

theorem pair_good (E : Env W c i e₂ N KD) {u u' : ℂ} {F F' : ArtinGalois.A9.LineParameters h → B.P → ℂ} (hF : Good W i ψ u F)
    (hF' : Good W i ψ u' F') (p : B.P) :
    Continuous (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => F t.1 p * st (F' t.2) (bar p)) ∧
    (∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, ‖F t.1 p * st (F' t.2) (bar p)‖ ≤ bT W i ψ p ^ 2) ∧
    (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => F t.1 p * st (F' t.2) (bar p)) ∈
      Spn (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) 0 := by
  have e : ∀ t, st (F' t) (bar p) = conj (F' t p) := fun t => by simp [st, ArtinGaloisProofs.CutoffMomentBound.bar_bar E.hM E.hB]
  simp only [e]
  refine ⟨((hF.cont p).comp continuous_fst).mul
    (Complex.continuous_conj.comp ((hF'.cont p).comp continuous_snd)), fun t => ?_, ?_⟩
  · rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hF.le _ _) (hF'.le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hF.le t.1 p))
  · have h0 : 0 ≤ Real.log (nm p) := Real.log_nonneg (by
      have := two_le_placeNorm₂ E.hM E.hB p; exact_mod_cast (by omega : 1 ≤ nm p))
    exact G2.le (add_nonneg h0 h0) ((G2.grd (GradedExponentials.grd h u) (GradedExponentials.grd h u')).mul'
      (G2.fst (GradedExponentials.grd h u') (hF.mem p)) (G2.snd (GradedExponentials.grd h u) (hF'.mem p)))

end ArtinGaloisProofs.LowProductMeanSteps
