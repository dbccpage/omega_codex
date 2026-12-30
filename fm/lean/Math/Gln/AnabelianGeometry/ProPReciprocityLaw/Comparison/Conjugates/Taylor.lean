import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
open MvPowerSeries Filter Topology Analytic
open scoped MvPowerSeries.WithPiTopology

variable {g p : ℕ} [Fact p.Prime] (ψ δ : Fin g → MvPowerSeries (Fin g) ℂ_[p])

def taylorTerm : ℕ → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]
  | 0, f => subst ψ f
  | k + 1, f => (k + 1 : ℂ_[p])⁻¹ • ∑ a, δ a * taylorTerm k (pderiv a f)

def onLine : MvPolynomial (Fin g) ℂ_[p] →ₐ[ℂ_[p]] Polynomial (MvPowerSeries (Fin g) ℂ_[p]) :=
  MvPolynomial.aeval fun a => .C (ψ a) + .C (δ a) * .X

theorem onLine_X (a : Fin g) : onLine ψ δ (.X a) = .C (ψ a) + .C (δ a) * .X :=
  MvPolynomial.aeval_X _ _

theorem eval_onLine (P : MvPolynomial (Fin g) ℂ_[p]) (t : MvPowerSeries (Fin g) ℂ_[p]) :
    (onLine ψ δ P).eval t = MvPolynomial.aeval (fun a => ψ a + δ a * t) P := by
  induction P using MvPolynomial.induction_on <;> simp [onLine_X, *]

theorem derivative_onLine (P : MvPolynomial (Fin g) ℂ_[p]) :
    (onLine ψ δ P).derivative = ∑ a, .C (δ a) * onLine ψ δ (P.pderiv a) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.derivative_mul, hP, MvPolynomial.pderiv_mul, map_add, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    simpa [Pi.single_apply, onLine_X] using mul_comm _ _

theorem taylorTerm_coe (k : ℕ) (P : MvPolynomial (Fin g) ℂ_[p]) :
    taylorTerm ψ δ k P = (onLine ψ δ P).coeff k := by
  induction k generalizing P with
  | zero => simp [taylorTerm, subst_coe, Polynomial.coeff_zero_eq_eval_zero, eval_onLine]
  | succ k ih =>
    simp only [taylorTerm, pderiv_coe, ih, ← Polynomial.coeff_C_mul, ← Polynomial.finsetSum_coeff]
    rw [← derivative_onLine, Polynomial.coeff_derivative, inv_smul_eq_iff₀ k.cast_add_one_ne_zero,
      mul_comm, smul_eq_C_mul]
    simp

variable {ψ δ} {f : MvPowerSeries (Fin g) ℂ_[p]} {M ρ : ℝ}

theorem continuous_subst_of_constantCoeff (h0 : ∀ a, constantCoeff (ψ a) = 0) :
    Continuous (subst ψ : MvPowerSeries (Fin g) ℂ_[p] → _) := continuous_pi fun e => by
  change Continuous fun f : MvPowerSeries (Fin g) ℂ_[p] => coeff e (subst ψ f)
  simp only [Series.coeff_subst_eq_sum h0]
  fun_prop

theorem continuous_taylorTerm (h0 : ∀ a, constantCoeff (ψ a) = 0) (k : ℕ) :
    Continuous (taylorTerm ψ δ k) := by
  induction k with
  | zero => exact continuous_subst_of_constantCoeff h0
  | succ k ih =>
    have (a : Fin g) : Continuous fun f : MvPowerSeries (Fin g) ℂ_[p] => pderiv a f :=
      continuous_pi fun e => by
        change Continuous fun f : MvPowerSeries (Fin g) ℂ_[p] => coeff e (pderiv a f)
        simp only [coeff_pderiv]
        fun_prop
    exact (continuous_finsetSum _ fun a _ => continuous_const.mul (ih.comp (this a))).const_smul
      (k + 1 : ℂ_[p])⁻¹

theorem isBound_polynomial (hρ : 0 ≤ ρ) : Series.IsBound ℂ_[p]
    fun M (x : Polynomial (MvPowerSeries (Fin g) ℂ_[p])) => ∀ k, BoundedBy (M * ρ ^ k) (x.coeff k) where
  nonneg h := by simpa using nonneg_of_boundedBy (h 0)
  mono h _ k := boundedBy_mono (h k) (by gcongr)
  one k := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    exacts [by simpa [h] using Analytic.boundedBy_one, Analytic.boundedBy_zero (by positivity)]
  add h h' k := by simpa using (h k).add (h' k)
  mul h h' k := by
    rw [Polynomial.coeff_mul]
    refine Analytic.boundedBy_sum (by simpa [mul_assoc] using nonneg_of_boundedBy ((h 0).mul (h' k)))
      fun x hx => boundedBy_mono ((h _).mul (h' _)) (le_of_eq ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    ring
  smul c h k := by
    rw [Polynomial.coeff_smul, mul_assoc]
    exact Analytic.boundedBy_smul le_rfl (h k)

section bounds
variable (hρ : 0 ≤ ρ) (hψ : ∀ a, BoundedBy 1 (ψ a)) (hδ : ∀ a, BoundedBy ρ (δ a))
include hρ hψ hδ

theorem boundedBy_taylorTerm {P : MvPolynomial (Fin g) ℂ_[p]}
    (hP : BoundedBy M (P : MvPowerSeries (Fin g) ℂ_[p])) (k : ℕ) :
    BoundedBy (M * ρ ^ k) (taylorTerm ψ δ k P) := by
  have B := isBound_polynomial (g := g) (p := p) hρ
  rw [taylorTerm_coe, onLine, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine B.sum (nonneg_of_boundedBy hP) (fun d _ => ?_) k
  rw [← Algebra.smul_def]
  refine B.mono (B.smul _ (B.monomial_of_one (fun a j => ?_) d)) (by simpa using hP d)
  obtain _ | _ | j := j
  · simpa using hψ a
  · simpa using hδ a
  · simpa using Analytic.boundedBy_zero (by positivity)

theorem boundedBy_taylorTerm_succ {P : MvPolynomial (Fin g) ℂ_[p]} (hM : 0 ≤ M)
    (hP : ∀ a, BoundedBy M (pderiv a (P : MvPowerSeries (Fin g) ℂ_[p]))) (k : ℕ) :
    BoundedBy ((k + 1 : ℕ) * ρ ^ (k + 1) * M) (taylorTerm ψ δ (k + 1) P) := by
  simp only [taylorTerm, pderiv_coe] at hP ⊢
  have hk : ‖(k + 1 : ℂ_[p])⁻¹‖ ≤ (k + 1 : ℕ) := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 k.cast_add_one_ne_zero)]
    exact_mod_cast Series.one_le_mul_norm_natCast (K := ℂ_[p]) p k.add_one_ne_zero
  exact boundedBy_mono (Analytic.boundedBy_smul hk (Analytic.boundedBy_sum (by positivity) fun a _ =>
    (hδ a).mul (boundedBy_taylorTerm hρ hψ hδ (hP a) k))) (le_of_eq (by ring))

theorem exists_boundedBy_remainder (h0 : ∀ a, constantCoeff (ψ a) = 0)
    (h0' : ∀ a, constantCoeff (δ a) = 0) (h1 : ρ < 1) (hf : ∀ a, IsBounded (pderiv a f)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, BoundedBy ε
      (subst (fun a => ψ a + δ a) f - ∑ k ∈ Finset.range (N + 1), taylorTerm ψ δ k f) := by
  obtain ⟨M, hM, hf⟩ : ∃ M, 0 ≤ M ∧ ∀ a, BoundedBy M (pderiv a f) :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun a => (hf a).elim fun M h =>
      (eventually_ge_atTop M).mono fun _ => boundedBy_mono h)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_self_mul_const_pow_of_lt_one hρ h1).mul_const
    M).eventually (ge_mem_nhds ((zero_mul M).trans_lt hε)))
  have key (P : MvPolynomial (Fin g) ℂ_[p])
      (hP : ∀ a, BoundedBy M (pderiv a (P : MvPowerSeries (Fin g) ℂ_[p]))) :
      BoundedBy ε (subst (fun a => ψ a + δ a) (P : MvPowerSeries (Fin g) ℂ_[p]) -
        ∑ k ∈ Finset.range (N + 1), taylorTerm ψ δ k P) := by
    have e := (onLine ψ δ P).eval_eq_sum_range' (n := N + 1 + (onLine ψ δ P).natDegree) (by omega) 1
    simp only [eval_onLine, mul_one, one_pow, ← taylorTerm_coe] at e
    rw [subst_coe, e, Finset.sum_range_add, add_sub_cancel_left]
    refine Analytic.boundedBy_sum hε.le fun k _ => ?_
    rw [add_right_comm]
    exact boundedBy_mono (boundedBy_taylorTerm_succ hρ hψ hδ hM hP _) (hN _ (by omega))
  refine ⟨N, fun e => ?_⟩
  have c := (WithPiTopology.continuous_coeff ℂ_[p] e).comp
    ((continuous_subst_of_constantCoeff (ψ := fun a => ψ a + δ a) (by simp [h0, h0'])).sub
      (continuous_finsetSum (Finset.range (N + 1)) fun k _ => continuous_taylorTerm (δ := δ) h0 k))
  refine le_of_tendsto' ((c.norm.tendsto f).comp (WithPiTopology.tendsto_trunc'_atTop f))
    fun m => key _ (fun a d => ?_) e
  rw [coeff_pderiv, MvPolynomial.coeff_coe, coeff_trunc']
  split_ifs
  · simpa only [coeff_pderiv] using hf a d
  · simpa

end bounds

variable {ψ' : Fin g → MvPowerSeries (Fin g) ℂ_[p]}

theorem boundedBy_subst_sub_subst (hf : BoundedBy 1 f) (h0 : ∀ a, constantCoeff (ψ a) = 0)
    (h0' : ∀ a, constantCoeff (ψ' a) = 0) (hρ : ρ ∈ Set.Ioo 0 1) (hψ : ∀ a, BoundedBy 1 (ψ a))
    (hδ : ∀ a, BoundedBy ρ (ψ' a - ψ a)) : BoundedBy ρ (subst ψ' f - subst ψ f) := fun e => by
  have B := Series.isBound_boundedBy (σ := Fin g) (K := ℂ_[p])
  have hψ' (a) : BoundedBy 1 (ψ' a) := by simpa using (B.mono (hδ a) hρ.2.le).add (hψ a)
  rw [map_sub, Series.coeff_subst_eq_sum h0, Series.coeff_subst_eq_sum h0', ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ.1.le fun d _ => ?_
  rw [← mul_sub, ← map_sub, ← coeff_smul]
  exact B.smul_prod_sub_prod hρ.1.le (fun a => B.pow_of_one (hψ' a) _) (fun a => B.pow_of_one (hψ a) _)
    _ (fun a => one_mul ρ ▸ Analytic.boundedBy_smul (hf d) (B.pow_sub_pow (hψ' a) (hψ a) (hδ a) _)) _ e

theorem isAnalyticElement_subst_sub_subst {κ : Type} {U : κ → MvPowerSeries (Fin g) ℂ_[p]}
    (hU : ∀ i, IsBounded (U i)) (hU' : ∀ i a, IsRegularSeries U (pderiv a (U i)))
    (hf : ∀ a, IsRegularSeries U (pderiv a f)) (h0 : ∀ a, constantCoeff (ψ a) = 0)
    (h0' : ∀ a, constantCoeff (ψ' a) = 0) (hρ : ρ ∈ Set.Ioo 0 1) (hψ : ∀ a, BoundedBy 1 (ψ a))
    (hδ : ∀ a, BoundedBy ρ (ψ' a - ψ a)) (aδ : ∀ a, IsAnalyticElement U (ψ' a - ψ a))
    (aψ : ∀ h, IsAnalyticElement U h → IsAnalyticElement U (subst ψ h)) :
    IsAnalyticElement U (subst ψ' f - subst ψ f) := .of_approx fun ε hε => by
  have key (k : ℕ) (h) (hh : IsRegularSeries U h) :
      IsAnalyticElement U (taylorTerm ψ (fun a => ψ' a - ψ a) k h) := by
    induction k generalizing h with
    | zero => exact aψ h hh.isAnalyticElement
    | succ k ih => exact .smul (.sum fun a _ => (aδ a).mul (ih _ (hh.pderiv (hU' · a))) hU) _
  obtain ⟨N, hN⟩ := exists_boundedBy_remainder hρ.1.le hψ hδ h0 (by simp [h0, h0']) hρ.2
    (fun a => (hf a).isBounded hU) hε
  simp only [add_sub_cancel, Finset.sum_range_succ', sub_add_eq_sub_sub_swap] at hN
  exact ⟨_, .sum fun k _ => .smul (.sum fun a _ => (aδ a).mul (key k _ (hf a)) hU) _, hN⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
