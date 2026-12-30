import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.Pairings
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD : ℝ}

theorem exp_sq_bound {X : Type} (f : X → ℝ) (g : X → ℂ) (hs : Summable f) (hle : ∀ x, ‖g x‖ ≤ f x) {M : ℝ}
    (hM : ∑' x, f x ≤ M) : ‖exp (∑' x, g x)‖ ≤ Real.exp M ∧ Real.exp (∑' x, ‖g x‖) ≤ Real.exp M := by
  have h1 : Summable fun x => ‖g x‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  have h2 : ∑' x, ‖g x‖ ≤ M := (h1.tsum_le_tsum hle hs).trans hM
  refine ⟨?_, Real.exp_le_exp.2 h2⟩
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 (((Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm h1)).trans h2)

theorem cutExp_eq_finite_sum (E : Env W c i e₂ N KD) (l : B.P → ℂ) {Y : ℝ} (hY : 0 < Y) :
    ArtinGalois.A6.lengthTruncatedExponential l Y = ∑ μ ∈ ((E.hM _ E.hB).2.1 (3 * Y)).2.toFinset,
      (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_contra hh
  refine hμ ?_
  have h3 : 3 < (len μ : ℝ) / Y := by rw [lt_div_iff₀ hY]; linarith [not_le.1 hh]
  have : 1 ≤ Real.log (len μ / Y) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  simp [η₀, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 this)]

theorem cut_good (E : Env W c i e₂ N KD) {U : Type} [TopologicalSpace U] {Gen : ℝ → Set (U → ℂ)}
    (hG : Grd Gen) (l : U → B.P → ℂ) (hc : ∀ p, Continuous fun t => l t p) (f : B.P → ℝ) (hf : Summable f)
    (hle : ∀ t p, ‖l t p‖ ≤ f p) (hm : ∀ p, (fun t => l t p) ∈ Spn Gen 0) {M Y : ℝ} (hM : ∑' p, f p ≤ M)
    (hY : 0 < Y) :
    Continuous (fun t => ArtinGalois.A6.lengthTruncatedExponential (l t) Y) ∧ (∀ t, ‖ArtinGalois.A6.lengthTruncatedExponential (l t) Y‖ ≤ Real.exp M) ∧
      (fun t => ArtinGalois.A6.lengthTruncatedExponential (l t) Y) ∈ Spn Gen 0 := by
  simp only [cutExp_eq_finite_sum E _ hY]
  refine ⟨?_, fun t => ?_, ?_⟩
  · refine continuous_finsetSum _ fun μ _ => (continuous_const.mul ?_).div_const _
    simp only [mono, Finsupp.prod]
    exact continuous_finsetProd _ fun p _ => (hc p).pow _
  · have hs : Summable fun p => ‖l t p‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle t) hf
    have H := ((E.hM _ E.hB).2.2.2.2.2.2.2 (l t) hs).2
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => ?_).trans (H.summable.sum_le_tsum _
      fun μ _ => by positivity))).trans ?_
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ?_) (Nat.cast_nonneg _)
      rw [η₀, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · rw [H.tsum_eq]
      exact (exp_sq_bound f _ hf (hle t) hM).2
  · have e : ∀ μ : B.P →₀ ℕ, (fun t => mono (l t) μ) ∈ Spn Gen 0 := fun μ => by
      simpa [Finsupp.sum] using hG.mono_mem E.hM E.hB l (fun _ => 0) hm μ
    have h2 : ∀ S : Finset (B.P →₀ ℕ), (∑ μ ∈ S, ((η₀ (Real.log (len μ / Y)) : ℂ) / fact μ) •
        fun t => mono (l t) μ) ∈ Spn Gen 0 := fun S =>
      Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (e μ)
    convert h2 (((E.hM _ E.hB).2.1 (3 * Y)).2.toFinset) using 1
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring

variable {h : ℕ} {ψ : Fin h → Option B.Form}

def KernelProductChange (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (e₃ e₄ : ℝ) (ζ : ℝ → ℂ) (u u' : ℂ) (t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h) : ℂ :=
  ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t.1 * conj (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' t.2) *
    ArtinGalois.A9.PairingTail W i ψ e₃ u u' t.1 t.2

def KernelProductChangeData (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (u u' : ℂ) (t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h) :
    B.P → ℂ :=
  ArtinGalois.A9.Θφ W i u t.1 + ArtinGalois.A9.Θψ W i ψ u t.1 + st (ArtinGalois.A9.Θφ W i u' t.2 + ArtinGalois.A9.Θψ W i ψ u' t.2)

theorem pairingTail_parts (E : Env W c i e₂ N KD) (hs : Summable fun p => bT W i ψ p ^ 2) {M : ℝ}
    (hM : ∑' p, bT W i ψ p ^ 2 ≤ M) (e₃ : ℝ) (hT : 0 < W.T i) (u u' : ℂ) :
    ∃ Num : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → ℂ, Continuous Num ∧ (∀ t, ‖Num t‖ ≤ Real.exp (4 * M)) ∧
      Num ∈ Spn (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) 0 ∧
      (∀ t, ArtinGalois.A9.PairingTail W i ψ e₃ u u' t.1 t.2 = exp (∑' p, (ArtinGalois.A9.Θφ W i u t.1 + ArtinGalois.A9.Θψ W i ψ u t.1) p *
        st (ArtinGalois.A9.Θφ W i u' t.2 + ArtinGalois.A9.Θψ W i ψ u' t.2) (bar p)) - Num t) ∧
      Continuous (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => ArtinGalois.A9.PairingTail W i ψ e₃ u u' t.1 t.2) ∧
      ∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, ‖ArtinGalois.A9.PairingTail W i ψ e₃ u u' t.1 t.2‖ ≤ Real.exp M + Real.exp (4 * M) := by
  have gr : Grd (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) := G2.grd (GradedExponentials.grd h u) (GradedExponentials.grd h u')
  have hY : 0 < W.T i ^ e₃ := Real.rpow_pos_of_pos hT _
  have key : ∀ {F F' : ArtinGalois.A9.LineParameters h → B.P → ℂ}, Good W i ψ u F → Good W i ψ u' F' →
      Continuous (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => ArtinGalois.A6.numReg (F t.1) (st (F' t.2)) (W.T i ^ e₃)) ∧
      (∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, ‖ArtinGalois.A6.numReg (F t.1) (st (F' t.2)) (W.T i ^ e₃)‖ ≤ Real.exp M) ∧
      (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => ArtinGalois.A6.numReg (F t.1) (st (F' t.2)) (W.T i ^ e₃)) ∈
        Spn (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) 0 := by
    intro F F' hF hF'
    exact cut_good E gr (fun t p => F t.1 p * st (F' t.2) (bar p)) (fun p => (pair_good E hF hF' p).1) _ hs
      (fun t p => (pair_good E hF hF' p).2.1 t) (fun p => (pair_good E hF hF' p).2.2) hM hY
  obtain ⟨a1, a2, a3⟩ := key (good_phi E u) (good_phi E u')
  obtain ⟨b1, b2, b3⟩ := key (good_phi E u) (good_psi E u')
  obtain ⟨c1, c2, c3⟩ := key (good_psi E u) (good_phi E u')
  obtain ⟨d1, d2, d3⟩ := key (good_psi E u) (good_psi E u')
  have hs' := fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => fun p =>
    (pair_good E (good_sum (ψ := ψ) E u) (good_sum (ψ := ψ) E u') p).2.1 t
  have hN : ∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, ArtinGalois.A9.PairingTail W i ψ e₃ u u' t.1 t.2 = exp (∑' p, (ArtinGalois.A9.Θφ W i u t.1 + ArtinGalois.A9.Θψ W i ψ u t.1) p *
      st (ArtinGalois.A9.Θφ W i u' t.2 + ArtinGalois.A9.Θψ W i ψ u' t.2) (bar p)) -
      (ArtinGalois.A6.numReg (ArtinGalois.A9.Θφ W i u t.1) (st (ArtinGalois.A9.Θφ W i u' t.2)) (W.T i ^ e₃) *
        ArtinGalois.A6.numReg (ArtinGalois.A9.Θφ W i u t.1) (st (ArtinGalois.A9.Θψ W i ψ u' t.2)) (W.T i ^ e₃) *
        ArtinGalois.A6.numReg (ArtinGalois.A9.Θψ W i ψ u t.1) (st (ArtinGalois.A9.Θφ W i u' t.2)) (W.T i ^ e₃) *
        ArtinGalois.A6.numReg (ArtinGalois.A9.Θψ W i ψ u t.1) (st (ArtinGalois.A9.Θψ W i ψ u' t.2)) (W.T i ^ e₃)) := fun t => rfl
  have hnum : ∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, ‖ArtinGalois.A6.numReg (ArtinGalois.A9.Θφ W i u t.1) (st (ArtinGalois.A9.Θφ W i u' t.2)) (W.T i ^ e₃) *
      ArtinGalois.A6.numReg (ArtinGalois.A9.Θφ W i u t.1) (st (ArtinGalois.A9.Θψ W i ψ u' t.2)) (W.T i ^ e₃) *
      ArtinGalois.A6.numReg (ArtinGalois.A9.Θψ W i ψ u t.1) (st (ArtinGalois.A9.Θφ W i u' t.2)) (W.T i ^ e₃) *
      ArtinGalois.A6.numReg (ArtinGalois.A9.Θψ W i ψ u t.1) (st (ArtinGalois.A9.Θψ W i ψ u' t.2)) (W.T i ^ e₃)‖ ≤ Real.exp (4 * M) := fun t => by
    simp only [norm_mul]
    refine (mul_le_mul (mul_le_mul (mul_le_mul (a2 t) (b2 t) (norm_nonneg _) (Real.exp_pos _).le) (c2 t)
      (norm_nonneg _) (by positivity)) (d2 t) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine ⟨_, ((a1.mul b1).mul c1).mul d1, hnum, ?_, hN, ?_, fun t => ?_⟩
  · simpa using gr.mul' (gr.mul' (gr.mul' a3 b3) c3) d3
  · simp only [hN]
    exact (Complex.continuous_exp.comp (continuous_tsum
      (fun p => (pair_good E (good_sum (ψ := ψ) E u) (good_sum (ψ := ψ) E u') p).1) hs
      fun p t => hs' t p)).sub (((a1.mul b1).mul c1).mul d1)
  · rw [hN]
    exact (norm_sub_le _ _).trans (add_le_add (exp_sq_bound _ _ hs (hs' t) hM).1 (hnum t))

end ArtinGaloisProofs.LowProductMeanSteps
