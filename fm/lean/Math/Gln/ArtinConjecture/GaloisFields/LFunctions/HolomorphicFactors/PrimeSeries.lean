import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.HolomorphyStrip
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
set_option autoImplicit false
open Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorsWithoutClearing
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

theorem conj_nat (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ s) = (n : ℂ) ^ conj s := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.conj_natCast]

theorem le_re_of_mem_rg {h : ℕ} {a b : ℝ} {z : Fin h → ℂ} (hz : z ∈ StripLineRegion Finset.univ a b) (k : Fin h) :
    a ≤ (z k).re := by
  have := hz k
  rw [if_pos (Finset.mem_univ k)] at this
  exact this.1

theorem update_mem_rg_of_re_mem_Ioo {h : ℕ} {a b : ℝ} {z : Fin h → ℂ} (hz : z ∈ StripLineRegion Finset.univ a b) (k : Fin h)
    {w : ℂ} (hw : a < w.re ∧ w.re < b) : Function.update z k w ∈ StripLineRegion Finset.univ a b := by
  intro j
  rw [if_pos (Finset.mem_univ j)]
  rcases eq_or_ne j k with rfl | hj
  · rw [Function.update_self]; exact ⟨hw.1.le, hw.2.le⟩
  · rw [Function.update_of_ne hj]
    have := hz j
    rwa [if_pos (Finset.mem_univ j)] at this

section series
variable {B : Places} {h : ℕ}

def ser (f : B.P → ℂ) (g : Fin h → B.P → ℂ) (z : Fin h → ℂ) : ℂ :=
  ∑' p, f p * ∑ a, g a p * (nm p : ℂ) ^ (-z a)

def primeSeriesMajorant (x : ℝ) (f : B.P → ℂ) (g : Fin h → B.P → ℂ) (p : B.P) : ℝ :=
  ∑ a, (‖sh f x p‖ ^ 2 + ‖sh (g a) x p‖ ^ 2) / 2

theorem term_le (hn : ∀ p : B.P, 2 ≤ nm p) (x : ℝ) (f : B.P → ℂ) (g : Fin h → B.P → ℂ)
    (z : Fin h → ℂ) (hz : ∀ a, 2 * x ≤ (z a).re) (p : B.P) :
    ‖f p * ∑ a, g a p * (nm p : ℂ) ^ (-z a)‖ ≤ primeSeriesMajorant x f g p := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two (hn p)
  have hr : (nm p : ℝ) ^ (-z a).re ≤ (nm p : ℝ) ^ (-x) * (nm p : ℝ) ^ (-x) := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    rw [neg_re]; linarith [hz a]
  simp only [sh, norm_mul, ArtinGaloisProofs.A6Triv.norm_nat_cpow _ (hn p), neg_re, ofReal_re]
  have := two_mul_le_add_sq (‖f p‖ * (nm p : ℝ) ^ (-x)) (‖g a p‖ * (nm p : ℝ) ^ (-x))
  have h2 : ‖f p‖ * (‖g a p‖ * (nm p : ℝ) ^ (-(z a).re)) ≤
      ‖f p‖ * (‖g a p‖ * ((nm p : ℝ) ^ (-x) * (nm p : ℝ) ^ (-x))) := by
    rw [neg_re] at hr; gcongr
  nlinarith

theorem summable_wgt {x : ℝ} {f : B.P → ℂ} {g : Fin h → B.P → ℂ}
    (hf : Summable fun p => ‖sh f x p‖ ^ 2) (hg : ∀ a, Summable fun p => ‖sh (g a) x p‖ ^ 2) :
    Summable (primeSeriesMajorant x f g) :=
  summable_sum fun a _ => (hf.add (hg a)).div_const 2

theorem exp_ser_le {x L : ℝ} (hn : ∀ p : B.P, 2 ≤ nm p) {f : B.P → ℂ} {g : Fin h → B.P → ℂ}
    (hf : Summable (fun p => ‖sh f x p‖ ^ 2) ∧ nsq (sh f x) ≤ L)
    (hg : ∀ a, Summable (fun p => ‖sh (g a) x p‖ ^ 2) ∧ nsq (sh (g a) x) ≤ L)
    (z : Fin h → ℂ) (hz : ∀ a, 2 * x ≤ (z a).re) : ‖exp (ser f g z)‖ ≤ Real.exp (h * L) := by
  have hw := summable_wgt hf.1 fun a => (hg a).1
  have ht := hw.of_nonneg_of_le (fun p => norm_nonneg _) (term_le hn x f g z hz)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (((re_le_norm _).trans (norm_tsum_le_tsum_norm ht)).trans
    ((ht.tsum_le_tsum (term_le hn x f g z hz) hw).trans ?_))
  rw [show (∑' p, primeSeriesMajorant x f g p) = ∑ a, ∑' p, (‖sh f x p‖ ^ 2 + ‖sh (g a) x p‖ ^ 2) / 2 from
    Summable.tsum_finsetSum fun a _ => (hf.1.add (hg a).1).div_const 2]
  calc _ ≤ ∑ _a : Fin h, L := Finset.sum_le_sum fun a _ => by
        rw [tsum_div_const, hf.1.tsum_add (hg a).1]
        have h1 := hf.2
        have h2 := (hg a).2
        simp only [nsq] at h1 h2
        linarith
    _ = _ := by simp

theorem ser_cont {x b : ℝ} (hn : ∀ p : B.P, 2 ≤ nm p) {f : B.P → ℂ} {g : Fin h → B.P → ℂ}
    (hw : Summable (primeSeriesMajorant x f g)) : ContinuousOn (ser f g) (StripLineRegion Finset.univ (2 * x) b) := by
  refine continuousOn_tsum (fun p => ?_) hw fun p z hz => term_le hn x f g z (le_re_of_mem_rg hz) p
  have h0 : (nm p : ℂ) ≠ 0 := by have := hn p; exact Nat.cast_ne_zero.2 (by omega)
  refine (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)).continuousOn
  exact Continuous.const_cpow (by fun_prop) (Or.inl h0)

theorem ser_diff {x b : ℝ} (hn : ∀ p : B.P, 2 ≤ nm p) {f : B.P → ℂ} {g : Fin h → B.P → ℂ}
    (hw : Summable (primeSeriesMajorant x f g)) {z : Fin h → ℂ} (hz : z ∈ StripLineRegion Finset.univ (2 * x) b) (k : Fin h) :
    DifferentiableOn ℂ (fun w => ser f g (Function.update z k w)) (ArtinGalois.BlockClearingSplit.strip (2 * x) b) := by
  refine Complex.differentiableOn_tsum_of_summable_norm hw (fun p => ?_)
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
    fun p w hw' => term_le hn x f g _ (le_re_of_mem_rg (update_mem_rg_of_re_mem_Ioo hz k hw')) p
  have h0 : (nm p : ℂ) ≠ 0 := by have := hn p; exact Nat.cast_ne_zero.2 (by omega)
  refine Differentiable.differentiableOn ((differentiable_const _).mul (Differentiable.fun_sum fun a _ => ?_))
  refine (differentiable_const _).mul (Differentiable.const_cpow ?_ (Or.inl h0))
  rcases eq_or_ne a k with rfl | ha
  · simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne ha]; fun_prop

end series

section data
variable {B : Base} (W : TowerWithFamilies B) {h : ℕ} (ψ : Fin h → Option B.Form)

def dd (a : Fin h) : B.P → ℂ := off W.S (dt B (ψ a))

theorem az_apply_eq_sum_conj_dd (z : Fin h → ℂ) (p : B.P) :
    az W ψ z p = ∑ a, conj (dd W ψ a (bar p)) * (nm p : ℂ) ^ (-z a) := by
  simp only [az, Finset.sum_apply, sh, st, dd]

theorem D_az_eq_exp_ser (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (z : Fin h → ℂ) :
    D W.φ (az W ψ z) = exp (ser W.φ (fun a p => conj (dd W ψ a p)) z) := by
  simp only [Places.D, pr, ser, az_apply_eq_sum_conj_dd, (hbar _).1, (hbar _).2]

theorem D_az' (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (z : Fin h → ℂ) :
    conj (D W.φ (az W ψ fun a => conj (z a))) = exp (ser (fun p => conj (W.φ p)) (dd W ψ) z) := by
  rw [D_az_eq_exp_ser W ψ hbar, ← exp_conj]
  simp only [ser, Complex.conj_tsum, map_mul, map_sum, conj_nat, Complex.conj_conj, map_neg]

variable {i : W.Fam} {y' υ α : ℝ} {z : Fin h → ℂ}

theorem lz_tz_eq_self (hz : ∀ a, (z a).re = 2 * y' + 2 * W.ι i) :
    ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' (ArtinGalois.BlockClearingSplit.tz υ α z) = z := by
  funext a
  apply Complex.ext <;> simp [ArtinGalois.CoefficientwiseIntegralClaims.lz, ArtinGalois.BlockClearingSplit.tz, hz a]

theorem lz_tz_eq_conj (hz : ∀ a, (z a).re = 2 * y' + 2 * W.ι i) :
    ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' (ArtinGalois.BlockClearingSplit.tz' υ α z) = fun a => conj (z a) := by
  funext a
  apply Complex.ext <;> simp [ArtinGalois.CoefficientwiseIntegralClaims.lz, ArtinGalois.BlockClearingSplit.tz', hz a]

end data

theorem data_bd {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (hn : ∀ p : B.P, 2 ≤ nm p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i →
      0 < W.ι i ∧ Real.exp (W.𝓛 i) = W.T i ∧
      (Summable (fun p => ‖sh W.φ (W.ι i) p‖ ^ 2) ∧ nsq (sh W.φ (W.ι i)) ≤ W.𝓛 i ∧
        ∀ p, ‖W.φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧
      ∀ Y, IsFormClass₂ B c.R Y → ∀ ψ ∈ Y, cd B ψ ≤ W.T i →
        Summable (fun p => ‖sh (off W.S (dt B ψ)) (W.ι i) p‖ ^ 2) ∧
        nsq (sh (off W.S (dt B ψ)) (W.ι i)) ≤ W.𝓛 i ∧
        ∀ p, ‖off W.S (dt B ψ) p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
  obtain ⟨K, hK, hKφ⟩ := hW.a4.b41
  obtain ⟨T₀, hT₀⟩ := hW.a4.b43 1 1 one_pos
  refine ⟨|K|, abs_nonneg _, max T₀ (Real.exp 1), fun i hi => ?_⟩
  have hT : 0 < W.T i := by linarith [hW.T1 i]
  have hL : 1 ≤ W.𝓛 i := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hi)
    rwa [Real.log_exp] at h
  have hι : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
  have hx : Real.log (W.T i) ^ (-10 : ℝ) ≤ W.ι i := by
    rw [TowerWithFamilies.ι, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  obtain ⟨hφ, hπ⟩ := hT₀ _ ((le_max_left _ _).trans hi) (W.ι i) hx
  have hoff : ∀ (f : B.P → ℂ), (∀ p, ‖f p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) →
      ∀ p, ‖off W.S f p‖ ≤ |K| * (nm p : ℝ) ^ (-c.ϑ) := fun f hf p => by
    unfold off; split
    · rw [norm_zero]; positivity
    · exact (hf p).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have hsφ := ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW (W.ι i) hι hn
  rw [one_mul] at hφ
  refine ⟨hι, Real.exp_log hT, ⟨hsφ, hφ, hoff _ hKφ⟩, fun Y hY ψ hψ hc => ?_⟩
  rcases hY with rfl | rfl
  · obtain ⟨π, rfl, hr⟩ := hψ
    have h := hπ π hr (by simpa [cd] using hc)
    rw [one_mul] at h
    exact ⟨hW.a4.summ π hr _ hι, h, hoff _ (hK π hr)⟩
  · cases hψ
    exact ⟨hsφ, hφ, hoff _ hKφ⟩

end ArtinGaloisProofs.FactorsWithoutClearing
