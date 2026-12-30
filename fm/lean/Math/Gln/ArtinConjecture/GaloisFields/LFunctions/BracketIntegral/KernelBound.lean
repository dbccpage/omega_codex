import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.Truncation
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places

abbrev J (h : ℕ) := Fin h ⊕ Fin 1
abbrev ThetaPartIndex (h : ℕ) := Option (Fin h) × Bool
structure BracketCopyData (B : Places) (h : ℕ) where
  f : B.P → ℂ
  g : Fin h → B.P → ℂ
  η : Fin h → ℝ → ℂ
  u : ℂ

variable {B : Places} {h : ℕ}

def qα (q : J h → ℂ) : ℂ := q (Sum.inr 0)
def leftCoordinates (q : J h → ℂ) : Fin h → ℂ := fun a => q (Sum.inl a)

def sgn (s : ThetaPartIndex h) : ℂ := if s.2 then -1 else 1
def BracketCopyData.d (C : BracketCopyData B h) (s : ThetaPartIndex h) : B.P → ℂ := match s.1 with
  | none => C.f
  | some a => C.g a
def BracketCopyData.w (C : BracketCopyData B h) (q : J h → ℂ) (s : ThetaPartIndex h) : ℂ :=
  (match s.1 with | none => C.u | some a => leftCoordinates q a - C.u) + if s.2 then qα q else 0
def BracketCopyData.A (C : BracketCopyData B h) (q : J h → ℂ) : B.P → ℂ := comb sgn C.d (C.w q)

def kz' (vdm : Bool) (η : Fin h → ℝ → ℂ) (j : ℝ) (z : Fin h → ℂ) : ℂ :=
  (if vdm then (Matrix.vandermonde fun a => exp (z a)).det else 1) * ∏ a, hat (η a) (z a) * exp (j * z a)
def BracketCopyData.dz (C : BracketCopyData B h) (z : Fin h → ℂ) : ℂ := D C.f (fun p => ∑ a, sh (C.g a) (z a) p)
def BracketCopyData.uncutKernel (C : BracketCopyData B h) (vdm : Bool) (j : ℝ) (Y : ℝ) (q : J h → ℂ) : ℂ :=
  kz' vdm C.η j (leftCoordinates q) * C.dz (leftCoordinates q) * (Y : ℂ) ^ qα q

lemma sgn_norm (s : ThetaPartIndex h) : ‖sgn s‖ ≤ 1 := by unfold sgn; split <;> simp

structure BracketCopyData.KernelCopyHypotheses₂ (C : BracketCopyData B h) (ϑ M L ι : ℝ) : Prop where
  good : ∀ s, IsBoundedSquareSummableDatum ϑ M L (ι / 2) (C.d s)
  cd : ∀ a, ContDiff ℝ 2 (C.η a)
  supp : ∀ a, tsupport (C.η a) ⊆ Icc (-(h : ℝ)) h
  bd : ∀ a, ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k (C.η a) ν‖ ≤ 1

lemma diff_prod {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : κ → E → ℂ} {x : E} (S : Finset κ)
    (hf : ∀ a, DifferentiableAt ℂ (f a) x) : DifferentiableAt ℂ (fun y => ∏ a ∈ S, f a y) x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp only [Finset.prod_insert ha]; exact (hf a).mul ih

variable (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity) {C : BracketCopyData B h} {ϑ M L ι : ℝ} (ok : C.KernelCopyHypotheses₂ ϑ M L ι)

lemma det_bd (z : Fin h → ℂ) :
    ‖(Matrix.vandermonde fun a => exp (z a)).det‖ ≤ (h.factorial : ℝ) * ∏ a, Real.exp (h * |(z a).re|) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (∏ a, Real.exp (h * |(z a).re|)) fun π _ => ?_).trans
    (le_of_eq (by simp [Fintype.card_perm])))
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  have : ‖(((Equiv.Perm.sign π : ℤ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  rw [this, one_mul, norm_prod, ← Equiv.prod_comp π (fun a => Real.exp (h * |(z a).re|))]
  gcongr with a
  rw [Matrix.vandermonde_apply, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)) ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.2.le) (abs_nonneg _)

include hm hB ok

lemma norm_kernelFactor_le_factorial_mul (vdm : Bool) {j : ℝ} (hj : 0 ≤ j) (σ t : Fin h → ℝ) (hσ : ∀ a, 0 ≤ σ a) :
    ‖kz' vdm C.η j (fun a => (σ a : ℂ) + t a * I)‖ ≤
      (h.factorial : ℝ) * (4 * h) ^ h * Real.exp ((2 * h + j) * ∑ a, σ a) * ∏ a, w1 (t a) := by
  unfold kz'
  rw [norm_mul]
  have h1 : ‖(if vdm then (Matrix.vandermonde fun a => exp ((σ a : ℂ) + t a * I)).det else 1)‖ ≤
      (h.factorial : ℝ) * ∏ a, Real.exp (h * σ a) := by
    split
    · refine (det_bd _).trans (le_of_eq ?_)
      simp [abs_of_nonneg (hσ _)]
    · rw [norm_one]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h.factorial_pos)
        (Finset.one_le_prod₀ fun a _ => Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hσ a)))
  have h2 : ‖∏ a, hat (C.η a) ((σ a : ℂ) + t a * I) * exp (j * ((σ a : ℂ) + t a * I))‖ ≤
      ∏ a, (4 * h * Real.exp ((h + j) * σ a) * w1 (t a)) := by
    rw [norm_prod]
    gcongr with a
    rw [norm_mul, Complex.norm_exp]
    have := hat_decay (by simp) (ok.cd a) (ok.supp a) (ok.bd a) (σ a) (t a) (E := Real.exp (h * σ a))
      fun ν hν => Real.exp_le_exp.2 (by nlinarith [hν.2, hσ a])
    refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp [add_mul, Real.exp_add]; ring
  refine (mul_le_mul h1 h2 (norm_nonneg _) ?_).trans (le_of_eq ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => (Real.exp_pos _).le)
  · simp only [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    rw [show (2 * (h : ℝ) + j) * ∑ a, σ a = h * ∑ a, σ a + (h + j) * ∑ a, σ a by ring, Real.exp_add]
    ring

lemma norm_mul_shift_bar_le_half_add_sq (a : Fin h) {z : ℂ} (hz : ι ≤ z.re) (p : B.P) : ‖C.f p * sh (C.g a) z (bar p)‖ ≤
    (‖sh C.f ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) (bar p)‖ ^ 2) / 2 := by
  rw [norm_mul, norm_sh hm hB, norm_sh hm hB, norm_sh hm hB, (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.1]
  simp only [ofReal_re]
  have hp : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (one_le_nm₂ hm hB p)
  have h1 : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ (-(ι / 2)) * (nm p : ℝ) ^ (-(ι / 2)) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_nm₂ hm hB p) (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (norm_nonneg _)).trans ?_
  nlinarith [sq_nonneg (‖C.f p‖ * (nm p : ℝ) ^ (-(ι / 2)) - ‖C.g a (bar p)‖ * (nm p : ℝ) ^ (-(ι / 2)))]

lemma summable_half_norm_sq_add_and_tsum_le (a : Fin h) : Summable (fun p => (‖sh C.f ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 +
    ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) (bar p)‖ ^ 2) / 2) ∧
    ∑' p, (‖sh C.f ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) (bar p)‖ ^ 2) / 2 ≤ L := by
  have h1 := ok.good (none, false)
  have h2 := ok.good (some a, false)
  have e2 : Summable fun p => ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) (bar p)‖ ^ 2 :=
    ((barEquiv hm hB).summable_iff (f := fun p => ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) p‖ ^ 2)).2 h2.summ
  have e1 : Summable fun p => ‖sh C.f ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 := h1.summ
  refine ⟨(e1.add e2).div_const _, ?_⟩
  rw [tsum_div_const, e1.tsum_add e2]
  have n1 : ∑' p, ‖sh C.f ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 ≤ L := h1.nsq
  have n2 : ∑' p, ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 ≤ L := h2.nsq
  rw [show ∑' p, ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) (bar p)‖ ^ 2 = ∑' p, ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 from
    (barEquiv hm hB).tsum_eq fun p => ‖sh (C.g a) ((ι / 2 : ℝ) : ℂ) p‖ ^ 2]
  linarith

lemma factor_eq_exp_sum_tsum {z : Fin h → ℂ} (hz : ∀ a, ι ≤ (z a).re) :
    C.dz z = exp (∑ a, ∑' p, C.f p * sh (C.g a) (z a) (bar p)) := by
  unfold BracketCopyData.dz D pr
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun a _ => Summable.of_norm_bounded (summable_half_norm_sq_add_and_tsum_le hm hB ok a).1 (norm_mul_shift_bar_le_half_add_sq hm hB ok a (hz a))]

lemma norm_dz_le_exp {z : Fin h → ℂ} (hz : ∀ a, ι ≤ (z a).re) : ‖C.dz z‖ ≤ Real.exp (h * L) := by
  rw [factor_eq_exp_sum_tsum hm hB ok hz]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ L fun a _ => ?_).trans (le_of_eq (by simp)))
  exact le_trans (tsum_of_norm_bounded (summable_half_norm_sq_add_and_tsum_le hm hB ok a).1.hasSum (norm_mul_shift_bar_le_half_add_sq hm hB ok a (hz a))) (summable_half_norm_sq_add_and_tsum_le hm hB ok a).2

lemma differentiableOn_tsum_mul_shift_bar (a : Fin h) : DifferentiableOn ℂ (fun z : ℂ => ∑' p, C.f p * sh (C.g a) z (bar p)) {z | ι < z.re} :=
  differentiableOn_tsum_of_summable_norm (summable_half_norm_sq_add_and_tsum_le hm hB ok a).1
    (fun p => by
      have h0 : (nm (bar p) : ℂ) ≠ 0 := by
        have := (bar_bar_and_placeNorm_and_place_and_two_le hm hB (bar p)).2.2.2; exact_mod_cast (by omega : nm (bar p) ≠ 0)
      intro z _
      simp only [sh]
      exact (((differentiableAt_id.neg.const_cpow (Or.inl h0)).const_mul _).const_mul _).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re) fun p z hz => norm_mul_shift_bar_le_half_add_sq hm hB ok a hz.le p

lemma differentiableAt_dz_qz {q : J h → ℂ} (hz : ∀ a, ι < (leftCoordinates q a).re) : DifferentiableAt ℂ (fun q => C.dz (leftCoordinates q)) q := by
  have hev : (fun q => C.dz (leftCoordinates q)) =ᶠ[𝓝 q] fun q => exp (∑ a, ∑' p, C.f p * sh (C.g a) (leftCoordinates q a) (bar p)) := by
    have : ∀ᶠ q' in 𝓝 q, ∀ a, ι < (leftCoordinates q' a).re := eventually_all.2 fun a => by
      have hc : Continuous fun q' : J h → ℂ => (leftCoordinates q' a).re := Complex.continuous_re.comp (continuous_apply _)
      exact hc.continuousAt.eventually_const_lt (hz a)
    exact this.mono fun q' hq => factor_eq_exp_sum_tsum hm hB ok fun a => (hq a).le
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  refine DifferentiableAt.cexp (DifferentiableAt.fun_sum fun a _ => ?_)
  have := (differentiableOn_tsum_mul_shift_bar hm hB ok a).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hz a))
  exact DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun q : J h → ℂ => leftCoordinates q a) (x := q) this (differentiableAt_apply (𝕜 := ℂ) (Sum.inl a) q)

lemma differentiableAt_uncutKernel (vdm : Bool) (j : ℝ) {Y : ℝ} (hY : 0 < Y)
    {q : J h → ℂ} (hz : ∀ a, ι < (leftCoordinates q a).re) : DifferentiableAt ℂ (C.uncutKernel vdm j Y) q := by
  have hap : ∀ k : J h, DifferentiableAt ℂ (fun q : J h → ℂ => q k) q := fun k => differentiableAt_apply k q
  have h2 : DifferentiableAt ℂ (fun q : J h → ℂ => kz' vdm C.η j (leftCoordinates q)) q := by
    unfold kz'
    refine DifferentiableAt.mul ?_ (diff_prod _ fun a => ?_)
    · cases vdm
      · simp
      · simp only [if_true, Matrix.det_vandermonde]
        exact diff_prod _ fun a => diff_prod _ fun b =>
          (hap (Sum.inl b)).cexp.sub (hap (Sum.inl a)).cexp
    · exact (DifferentiableAt.fun_comp' q ((hat_differentiable (ok.cd a).continuous
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport _).trans (ok.supp a)))).differentiableAt) (hap (Sum.inl a))).mul
        (((hap (Sum.inl a)).const_mul (j : ℂ)).cexp)
  have h4 : DifferentiableAt ℂ (fun q : J h → ℂ => (Y : ℂ) ^ qα q) q :=
    (hap _).const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  exact (h2.mul (differentiableAt_dz_qz hm hB ok hz)).mul h4

lemma norm_uncutKernel_le (vdm : Bool) {j : ℝ} (hj : 0 ≤ j) {Y : ℝ} (hY : 0 < Y) (σ s : J h → ℝ)
    (hz : ∀ a, ι ≤ σ (Sum.inl a)) (hι : 0 ≤ ι) :
    ‖C.uncutKernel vdm j Y (ln σ s)‖ ≤ ((h.factorial : ℝ) * (4 * h) ^ h) * Real.exp ((2 * h + j) * ∑ a, σ (Sum.inl a)) *
      Real.exp (h * L) * Y ^ σ (Sum.inr 0) * ∏ a, w1 (s (Sum.inl a)) := by
  have h2 := norm_kernelFactor_le_factorial_mul hm hB ok vdm hj (fun a => σ (Sum.inl a)) (fun a => s (Sum.inl a)) fun a => hι.trans (hz a)
  have h3 : ‖C.dz (leftCoordinates (ln σ s))‖ ≤ Real.exp (h * L) := norm_dz_le_exp hm hB ok fun a => by simpa [leftCoordinates, ln] using hz a
  have h4 : ‖(Y : ℂ) ^ qα (ln σ s)‖ = Y ^ σ (Sum.inr 0) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [qα, ln]
  unfold BracketCopyData.uncutKernel
  simp only [norm_mul, h4]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (norm_nonneg _) (le_trans (norm_nonneg _) h2))
    (Real.rpow_nonneg hY.le _)).trans (le_of_eq ?_)
  ring

end ArtinGaloisProofs.EmptyConfigurationTerm
