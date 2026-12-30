import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements

open Filter Complex Topology Polynomial
open GaussianFoundations QuaternionForms GaussianFoundations.Zeros.LFun

noncomputable section
namespace GeneralLinearForms.Local.OnePrime
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem eul_add (A B : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (A + B) x = eulerFactorPolynomial A x * eulerFactorPolynomial B x := by simp [eulerFactorPolynomial]

theorem norm_ps_le {A : Multiset ℂ} (h : ∀ z ∈ A, ‖z‖ ≤ 1) (j : ℕ) : ‖ps j A‖ ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [ps]
  | cons a A ih =>
    have := pow_le_one₀ (n := j) (norm_nonneg a) (h a (by simp))
    have := ih fun z hz => h z (by simp [hz])
    simp only [ps, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at this ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; push_cast; linarith

theorem log_eul {A : Multiset ℂ} (h : ∀ z ∈ A, ‖z‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ l, HasSum (fun j : ℕ+ => ps j A / (j : ℕ) * x ^ (j : ℕ)) l ∧ exp (-l) = eulerFactorPolynomial A x := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [ps], by simp [eulerFactorPolynomial]⟩
  | cons a A ih =>
    obtain ⟨l, h1, h2⟩ := ih fun z hz => h z (by simp [hz])
    have ha : ‖a * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg x) (h a (by simp))).trans_lt hx
    have h3 : HasSum (fun j : ℕ+ => (a * x) ^ (j : ℕ) / (j : ℕ)) (-log (1 - a * x)) :=
      (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ => (a * x) ^ n / (n : ℂ))).2 (by exact_mod_cast hasSum_taylorSeries_neg_log' ha)
    refine ⟨_, (h3.add h1).congr_fun fun j => ?_, ?_⟩
    · simp only [ps, Multiset.map_cons, Multiset.sum_cons]; ring
    · rw [neg_add, exp_add, neg_neg, h2, exp_log (sub_ne_zero.2 fun e => by simp [← e] at ha)]; simp [eulerFactorPolynomial]

variable {p : ℕ}

theorem norm_cpow_lt (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa using hs)

theorem cpow_neg_mul (s : ℂ) (j : ℕ) : (p : ℂ) ^ (-(j : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ j := by
  rw [← cpow_nat_mul]; congr 1; ring

theorem eq_zero_of_hasSum (hp : p.Prime) {c : ℕ → ℂ} (h : ∀ s : ℂ, 0 < s.re → HasSum (fun j : ℕ+ => c j * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)) 0)
    (j : ℕ+) : c j = 0 := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have e : HasFPowerSeriesAt 0 (FormalMultilinearSeries.ofScalars ℂ fun n => if n = 0 then 0 else c n) (0 : ℂ) := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with x hx
    rw [← hasSum_nat_add_iff' 1]
    by_cases h0 : x = 0
    · simp [h0]
    have hs : (p : ℂ) ^ (-(-log x / Real.log p : ℂ)) = x := by
      rw [cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero), ← natCast_log, neg_div, neg_neg,
        mul_div_cancel₀ _ (by exact_mod_cast hl.ne'), exp_log h0]
    have := h (-log x / Real.log p) (by
      rw [div_ofReal_re, neg_re, log_re]
      exact div_pos (neg_pos.2 (Real.log_neg (norm_pos_iff.2 h0) (by simpa using hx))) hl)
    simp only [cpow_neg_mul, hs] at this
    simpa [mul_comm] using (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ => c n * x ^ n)).1 this
  simpa using (FormalMultilinearSeries.coeff_ofScalars (n := j)).symm.trans (congrArg (·.coeff j) e.eq_zero : _ = (0 : ℂ))

theorem loc_inj (hp : p.Prime) {b c : ℕ → ℂ} {d d' : ℝ} (hb : ∀ j, ‖b j‖ ≤ d) (hc : ∀ j, ‖c j‖ ≤ d')
    (h : ∀ s : ℂ, 0 < s.re → exp (loc b p s) = exp (loc c p s)) (j : ℕ+) : b j = c j := by
  have hl : -log (p : ℂ) ≠ 0 := by
    rw [← natCast_log]; exact_mod_cast (neg_ne_zero.2 (Real.log_pos (by exact_mod_cast hp.one_lt)).ne')
  refine sub_eq_zero.1 (eq_zero_of_hasSum hp (c := fun j => b j - c j) (fun s hs => ?_) j)
  have n : {s : ℂ | 0 < s.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have e : deriv (fun s => exp (loc b p s)) s = deriv (fun s => exp (loc c p s)) s := EventuallyEq.deriv_eq (mem_of_superset n h)
  rw [deriv_cexp ((differentiableOn_loc hp fun j _ => hb j).differentiableAt n),
    deriv_cexp ((differentiableOn_loc hp fun j _ => hc j).differentiableAt n), h s hs, mul_right_inj' (exp_ne_zero _)] at e
  have := (AutomorphicGLn.Input.Continuation.hasSum_deriv_loc hp (fun j _ => hb j) hs).sub (AutomorphicGLn.Input.Continuation.hasSum_deriv_loc hp (fun j _ => hc j) hs)
  rw [e, sub_self, ← mul_zero (-log (p : ℂ))] at this
  exact (hasSum_mul_left_iff hl).1 (this.congr_fun fun j => by ring)

theorem terms_eq (hp : p.Prime) {b : ℕ → ℂ} {d : ℝ} (hb : ∀ j, ‖b j‖ ≤ d) {A B : Multiset ℂ} (hA : ∀ z ∈ A + B, ‖z‖ ≤ 1)
    (h : ∀ s : ℂ, 0 < s.re → exp (loc b p s) = eulerFactorPolynomial B ((p : ℂ) ^ (-s)) / eulerFactorPolynomial A ((p : ℂ) ^ (-s))) (j : ℕ+) : b j = ps j A - ps j B := by
  have a : ∀ z ∈ A, ‖z‖ ≤ 1 := fun z hz => hA z (by simp [hz])
  have a' : ∀ z ∈ B, ‖z‖ ≤ 1 := fun z hz => hA z (by simp [hz])
  refine loc_inj hp (c := fun j => ps j A - ps j B) hb (fun j => (norm_sub_le _ _).trans (add_le_add (norm_ps_le a j) (norm_ps_le a' j)))
    (fun s hs => ?_) j
  obtain ⟨l, h1, h2⟩ := log_eul a (norm_cpow_lt hp hs)
  obtain ⟨m, h3, h4⟩ := log_eul a' (norm_cpow_lt hp hs)
  rw [h s hs, ← h2, ← h4, ← exp_sub, neg_sub_neg, ← (h1.sub h3).tsum_eq, Zeros.LFun.loc]
  congr 2; ext j; rw [cpow_neg_mul]; ring

theorem det_eq_eul {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.det (1 - c • T) = eulerFactorPolynomial T.charpoly.roots c := by
  have e : 1 - c • T = c • (algebraMap ℂ (Module.End ℂ V) c⁻¹ - T) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have s := IsAlgClosed.splits T.charpoly
  rw [e, LinearMap.det_smul, ← LinearMap.eval_charpoly, ← T.charpoly_natDegree, s.natDegree_eq_card_roots,
    s.eval_eq_prod_roots_of_monic T.charpoly_monic, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul, eulerFactorPolynomial]
  congr 2; ext z; field_simp

theorem rational [hp : Fact p.Prime] {χ : WeilGroup p × Lie.S3 → ℂ} {M : ℂ → ℂ} (h : FactorOf (WeilGroup.Basic p) χ M) :
    ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧ ∀ s : ℂ, M s = eulerFactorPolynomial B ((p : ℂ) ^ (-s)) / eulerFactorPolynomial A ((p : ℂ) ^ (-s)) := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction h with
  | zero => exact ⟨0, 0, by simp, by simp [eulerFactorPolynomial]⟩
  | add _ _ h h' =>
    obtain ⟨A, B, h1, h2⟩ := h
    obtain ⟨A', B', h3, h4⟩ := h'
    refine ⟨A + A', B + B', fun z hz => ?_, fun s => by rw [Pi.mul_apply, h2, h4, eul_add, eul_add, div_mul_div_comm]⟩
    rw [add_add_add_comm, Multiset.mem_add] at hz
    exact hz.elim (h1 z) (h3 z)
  | neg _ h =>
    obtain ⟨A, B, h1, h2⟩ := h
    exact ⟨B, A, add_comm A B ▸ h1, fun s => by rw [Pi.inv_apply, h2, inv_div]⟩
  | basic h =>
    obtain @⟨V, _, _, _, π, n, θ, hπ, -⟩ := h
    refine ⟨(π.toInvariants (WeilGroup.inertia p) θ).charpoly.roots.map (· * (p : ℂ) ^ (-(n / 2 : ℂ))), 0, fun z hz => ?_, fun s => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (add_zero (_ : Multiset ℂ) ▸ hz)
      obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2 (isRoot_of_mem_roots hy)).exists_hasEigenvector
      have e : ‖y‖ * ‖(v : V)‖ = 1 * ‖(v : V)‖ := by
        rw [← norm_smul, one_mul, ← hπ.1 θ v]
        exact congrArg (fun x : (Representation.invariants _) => ‖(x : V)‖) hv.apply_eq_smul.symm
      have e' := mul_right_cancel₀ (by simpa using hv.2) e
      refine ⟨mul_ne_zero (by rintro rfl; simp at e') (by simp [p0]), ?_⟩
      rw [norm_mul, e', one_mul, norm_natCast_cpow_of_pos hp.out.pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le) (by simp; positivity)
    · beta_reduce
      rw [det_eq_eul _ (by simp [p0]), neg_add, cpow_add _ _ p0]
      simp [eulerFactorPolynomial, mul_comm, mul_left_comm]

end GeneralLinearForms.Local.OnePrime
