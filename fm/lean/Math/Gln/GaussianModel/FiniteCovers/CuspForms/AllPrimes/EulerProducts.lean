import Gln.GaussianModel.Foundations.Hecke.LFunctions.EulerProduct
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Complex Filter Topology GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open scoped Real

variable {F : Type} [Field F] [NumberField F] {a : Power F → ℂ} {s : ℂ} {C : ℝ} {v : HeightOneSpectrum (𝓞 F)}

def term (a : Power F → ℂ) (s : ℂ) (x : Power F) : ℂ := a x / ((x.2 : ℕ) * (size x : ℂ) ^ s)

variable (F) in
def regular : Submodule ℂ (Power F → ℂ) where
  carrier := {a | ∃ ℓ Φ : ℂ → ℂ, Meromorphic Φ ∧ (∀ s : ℂ, 1 < s.re → HasSum (term a s) (ℓ s) ∧ HasDerivAt ℓ (Φ s) s) ∧
    ∀ᶠ t : ℝ in atTop, ContinuousAt Φ (t * I)}
  zero_mem' := ⟨0, 0, .const 0, fun s _ => ⟨hasSum_zero.congr_fun (by simp [term]), hasDerivAt_const ..⟩, .of_forall fun _ => continuousAt_const⟩
  add_mem' := fun ⟨ℓ, Φ, m, h, c⟩ ⟨ℓ', Φ', m', h', c'⟩ => ⟨ℓ + ℓ', Φ + Φ', m.add m',
    fun s l => ⟨((h s l).1.add (h' s l).1).congr_fun fun _ => add_div .., (h s l).2.add (h' s l).2⟩, (c.and c').mono fun _ c => c.1.add c.2⟩
  smul_mem' z _ := fun ⟨ℓ, Φ, m, h, c⟩ => ⟨(z * ℓ ·), (z * Φ ·), (Meromorphic.const z).mul m,
    fun s l => ⟨((h s l).1.mul_left z).congr_fun fun _ => mul_div_assoc .., (h s l).2.const_mul z⟩, c.mono fun _ c => c.const_mul z⟩

theorem norm_term_le (b : ∀ x, ‖a x‖ ≤ C) {σ : ℝ} (l : σ ≤ s.re) (x) : ‖term a s x‖ ≤ C * ‖(1 : Hecke F).logTerm σ x‖ := by
  have p : 0 < size x := pow_pos (isPrimePow_absNorm _).pos _
  have := (norm_nonneg _).trans (b x)
  simp only [term, Hecke.logTerm, Hecke.one_χ x.1.ne_bot, one_pow, norm_div, norm_one, mul_one_div, norm_mul, norm_natCast_cpow_of_pos p, norm_natCast, ofReal_re]
  gcongr
  exacts [b x, Nat.one_le_cast.2 p]

theorem summable_term (b : ∀ x, ‖a x‖ ≤ C) (l : 1 < s.re) : Summable (term a s) :=
  ((Hecke.summable_logTerm 1 (s := s.re) l).norm.mul_left C).of_norm_bounded (norm_term_le b le_rfl)

theorem mem_regular (b : ∀ x, ‖a x‖ ≤ C) {L : ℂ → ℂ} (m : Meromorphic L) (e : ∀ s : ℂ, 1 < s.re → L s = exp (∑' x, term a s x))
    (h : ∀ᶠ t : ℝ in atTop, AnalyticAt ℂ L (t * I) ∧ L (t * I) ≠ 0) : a ∈ regular F := by
  refine ⟨fun s => ∑' x, term a s x, _, m.logDeriv, fun s l => ⟨(summable_term b l).hasSum, ?_⟩, h.mono fun t h => (h.1.deriv.div h.1 h.2).continuousAt⟩
  obtain ⟨σ, p, q⟩ := exists_between l
  have d := ((differentiableOn_tsum_of_summable_norm (F := fun x s => term a s x) ((Hecke.summable_logTerm 1 (s := σ) p).norm.mul_left C) (fun x s _ => ?_)
    (isOpen_re σ) fun x s l => norm_term_le b l.out.le x).differentiableAt ((isOpen_re σ).mem_nhds q)).hasDerivAt
  · rwa [logDeriv_apply, (d.cexp.congr_of_eventuallyEq (eventually_of_mem ((isOpen_re 1).mem_nhds l) e)).deriv, e s l, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have n : (size x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (isPrimePow_absNorm _).ne_zero)
  exact ((differentiableAt_const _).div ((differentiableAt_id.const_cpow (.inl n)).const_mul _) (mul_ne_zero (by simp) (cpow_ne_zero_iff.2 (.inl n)))).differentiableWithinAt

theorem hasSum_term {z : ℂ} (b : ‖z‖ ≤ 1) (l : 1 < s.re) (v : HeightOneSpectrum (𝓞 F)) :
    HasSum (fun k => term (fun x => z ^ (x.2 : ℕ)) s (v, k)) (-log (1 - z * (v.asIdeal.absNorm : ℂ) ^ (-s))) ∧
      1 - z * (v.asIdeal.absNorm : ℂ) ^ (-s) ∈ slitPlane := by
  have q := (isPrimePow_absNorm v).one_lt
  have h : ‖z * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
    grw [norm_mul, b, one_mul, norm_natCast_cpow_of_pos q.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast q) (by simp; linarith)
  refine ⟨((PNat.coe_injective.hasSum_iff fun n k => ?_).2 (hasSum_taylorSeries_neg_log h)).congr_fun fun n => ?_,
    mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])⟩
  · simp [Nat.eq_zero_of_not_pos fun p => k ⟨⟨n, p⟩, rfl⟩]
  simp only [term, size, Function.comp, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg]; ring

theorem hasProd_term {z : HeightOneSpectrum (𝓞 F) → ℂ} (b : ∀ v, ‖z v‖ ≤ 1) (l : 1 < s.re) :
    HasProd (fun v => (1 - z v * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (exp (∑' x, term (fun x => z x.1 ^ (x.2 : ℕ)) s x)) :=
  ((summable_term (a := fun x => z x.1 ^ (x.2 : ℕ)) (fun x => (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (b x.1))) l).hasSum.prod_fiberwise
    fun v => (hasSum_term (b v) l v).1).cexp.congr_fun fun v => by simp [exp_neg, exp_log (slitPlane_ne_zero (hasSum_term (b v) l v).2)]

def circlePowerSequenceHom : Circle →* ℕ+ → ℂ := ⟨⟨fun z k => z ^ (k : ℕ), by ext; simp⟩, fun _ _ => by ext; simp [mul_pow]⟩

def waves : Subalgebra ℂ (ℕ+ → ℂ) := Algebra.adjoin ℂ (MonoidHom.mrange circlePowerSequenceHom)

theorem mem_waves {z : ℂ} (h : ‖z‖ = 1) : (fun k : ℕ+ => z ^ (k : ℕ)) ∈ waves := Algebra.subset_adjoin ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

theorem frequently_cpow {z : ℂ} (h : ‖z‖ = 1) (v : HeightOneSpectrum (𝓞 F)) : ∃ᶠ t : ℝ in atTop, z * (v.asIdeal.absNorm : ℂ) ^ (-(t * I)) = 1 := by
  have q := (isPrimePow_absNorm v).one_lt
  have p : 0 < Real.log v.asIdeal.absNorm := Real.log_pos (mod_cast q)
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).1 h
  refine ((tendsto_atTop_add_const_left _ θ (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)).atTop_div_const p).frequently (.of_forall fun n => ?_)
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 q.pos.ne'), ← exp_add, exp_eq_one_iff, ← natCast_log]
  generalize Real.log _ = x at p
  have := ofReal_ne_zero.2 p.ne'
  exact ⟨-n, by push_cast; field_simp; ring⟩

theorem eq_zero_of_single (h : a ∈ regular F) (o : ∀ w ≠ v, ∀ k, a (w, k) = 0) (e : (fun k => a (v, k)) ∈ waves) (k) : a (v, k) = 0 := by
  classical
  rw [← Subalgebra.mem_toSubmodule, waves, Algebra.adjoin_eq_span, Submonoid.closure_eq, MonoidHom.coe_mrange, Finsupp.mem_span_range_iff_exists_finsupp] at e
  obtain ⟨c, e⟩ := e
  replace e (k) : a (v, k) = ∑ z ∈ c.support, c z * (z : ℂ) ^ (k : ℕ) := by simpa [Finsupp.sum, circlePowerSequenceHom] using (congrFun e k).symm
  refine (e k).trans (Finset.sum_eq_zero fun y my => mul_eq_zero_of_left ?_ _)
  obtain ⟨ℓ, Φ, m, h, high⟩ := h
  obtain ⟨t, one, cont⟩ := ((frequently_cpow y.norm_coe v).and_eventually high).exists
  have series (z : Circle) {s} (l) := hasSum_term (s := s) z.norm_coe.le l v
  have big := (isPrimePow_absNorm v).one_lt
  have lg : log v.asIdeal.absNorm ≠ 0 := natCast_log ▸ ofReal_ne_zero.2 (Real.log_pos (mod_cast big)).ne'
  have n : (v.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 big.pos.ne'
  generalize (v.asIdeal.absNorm : ℂ) = q at series lg n one
  have d (z : Circle) (s : ℂ) : HasDerivAt (fun s => 1 - z * q ^ (-s)) (z * q ^ (-s) * log q) s :=
    ((((hasDerivAt_neg' s).const_cpow (.inl n)).const_mul _).const_sub 1).congr_deriv (by ring)
  have dq : Differentiable ℂ fun s : ℂ => q ^ (-s) := differentiable_neg.const_cpow (.inl n)
  have mq : Meromorphic fun s : ℂ => q ^ (-s) := fun s => (dq.analyticAt s).meromorphicAt
  let Ψ (s : ℂ) := ∑ z ∈ c.support, c z * -(z * q ^ (-s) * log q / (1 - z * q ^ (-s)))
  have m' : Meromorphic Ψ := Meromorphic.fun_sum fun z _ =>
    (Meromorphic.const _).mul ((((Meromorphic.const _).mul mq).mul (.const _)).div ((Meromorphic.const 1).sub ((Meromorphic.const _).mul mq))).neg
  have eq (s : ℂ) (l : 1 < s.re) : Φ s = Ψ s := (h s l).2.unique <|
    (HasDerivAt.fun_sum fun z _ => ((d z s).clog (series z l).2).neg.const_mul (c z)).congr_of_eventuallyEq <|
      eventually_of_mem ((isOpen_re 1).mem_nhds l) fun s l => (((Prod.mk_right_injective v).hasSum_iff fun x n => by
        simp [term, o x.1 (fun e => n ⟨x.2, e ▸ rfl⟩) x.2]).2 (h s l).1).unique <|
          (hasSum_sum fun z _ => (series z l).1.mul_left (c z)).congr_fun fun k => by simp [term, e, Finset.sum_div, mul_div_assoc]
  have near := meromorphicOrderAt_eq_top_iff.1 ((m.sub m').meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (x := 2) (y := t * I) isPreconnected_univ
    trivial trivial (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds (eventually_of_mem ((isOpen_re 1).mem_nhds (by simp)) fun s l => sub_eq_zero.2 (eq s l)))))
  have zero : Tendsto (fun s => 1 - y * q ^ (-s)) (𝓝 (t * I)) (𝓝 0) := by simpa [one] using (d y (t * I)).continuousAt.tendsto
  have top (z : Circle) := ((dq.continuous.tendsto (t * I)).const_mul (z : ℂ)).mul_const (log q)
  have lim := zero.mul (cont.tendsto.sub (tendsto_finsetSum (c.support.erase y) fun z k => ((top z).div (d z _).continuousAt fun e =>
    Finset.ne_of_mem_erase k (Circle.ext (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one one) (one.trans (sub_eq_zero.1 e)).symm))).neg.const_mul (c z)))
  simpa [one, lg] using tendsto_nhds_unique_of_eventuallyEq (((top y).const_mul (-c y)).mono_left nhdsWithin_le_nhds) (lim.mono_left nhdsWithin_le_nhds) <|
    (near.and ((d y (t * I)).eventually_ne (c := 0) (by rwa [one, one_mul]))).mono fun s ⟨e, n⟩ => by
      simp only [sub_eq_zero.1 e, Ψ, ← Finset.add_sum_erase _ _ my, Pi.div_apply, add_sub_cancel_right]; field_simp

end FiniteCoverTheory.Forms.AllPrimesCuspForms
