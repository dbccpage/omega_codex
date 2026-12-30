import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.AbsoluteCoefficientSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.BiasCoefficient
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.LargeMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound ArtinGalois.HankelTransformContinuation

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem expSum_of {σ a b : ℝ} {F : ℂ → ℂ} {κ : Type} (s : Finset κ) (ν : κ → ℝ) (f : κ → ℂ)
    (hν : ∀ k ∈ s, |ν k| ≤ a) (hf : ∑ k ∈ s, ‖f k‖ ≤ b)
    (hF : ∀ u : ℂ, u.re = σ → F u = ∑ k ∈ s, f k * exp (-((ν k : ℂ) * u))) : ArtinGalois.A9.ExpSum σ a b F := by
  refine ⟨s.image ν, fun r => ∑ k ∈ s.filter (fun k => ν k = r), f k, ?_, ?_, fun u hu => ?_⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
    exact hν k hk
  · refine le_trans (Finset.sum_le_sum fun r _ => norm_sum_le _ _) ?_
    rwa [Finset.sum_fiberwise_of_maps_to fun k hk => Finset.mem_image_of_mem ν hk]
  · rw [hF u hu, ← Finset.sum_fiberwise_of_maps_to (g := ν) (t := s.image ν) fun k hk => Finset.mem_image_of_mem ν hk]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]

theorem norm_etaP_le_one_and_eq_zero (i : W.Fam) (x ν : ℝ) : ‖ArtinGalois.A9.ηP W i x ν‖ ≤ 1 ∧
    (x * ArtinGalois.A9.lX W i + 1 < ν → ArtinGalois.A9.ηP W i x ν = 0) := by
  constructor
  · simp only [ArtinGalois.A9.ηP, η₀, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · intro h
    simp only [ArtinGalois.A9.ηP, η₀]
    rw [Real.smoothTransition.zero_of_nonpos (x := 1 - (ν - x * ArtinGalois.A9.lX W i)) (by linarith)]
    simp

def upTo (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (Y : ℝ) : Finset (B.P →₀ ℕ) :=
  (((hM B.toPlaces ax.pl).2.1 Y).2).toFinset

theorem act_eq (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (x : ℝ) {Y : ℝ} (hY : 0 < Y)
    (hxY : x * ArtinGalois.A9.lX W i + 1 ≤ Real.log Y) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) :
    ArtinGalois.A9.act W i (ArtinGalois.A9.ηP W i x) Φ u = ∑ μ ∈ upTo hM ax Y,
      (ArtinGalois.A9.ηP W i x (Real.log (len μ)) * mono (sh W.φ u) μ) • MvPowerSeries.coeff μ Φ := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  simp only [upTo, Set.Finite.coe_toFinset]
  show (len μ : ℝ) ≤ Y
  by_contra h
  refine hμ ?_
  simp [(norm_etaP_le_one_and_eq_zero i x _).2 (lt_of_le_of_lt hxY (Real.log_lt_log hY (not_le.1 h)))]

structure LargenessConditions (W : TowerWithFamilies B) (i : W.Fam) : Prop where
  lX : 3 ≤ ArtinGalois.A9.lX W i
  X1 : 1 < W.X i

theorem lg (ax : W.Ax c) (i : W.Fam) (h : Real.exp 3 ≤ W.T i) : LargenessConditions W i := by
  have hT : 0 < W.T i := by linarith [ax.T1 i]
  have hl : 3 ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le hT).2 h
  have hN : 1 ≤ W.N := by unfold TowerWithFamilies.N; omega
  refine ⟨?_, one_lt_pow₀ (by linarith [ax.T1 i]) (by omega)⟩
  rw [ArtinGalois.A9.lX, TowerWithFamilies.X, Real.log_pow]
  nlinarith [(Nat.one_le_cast.2 hN : (1 : ℝ) ≤ W.N)]

theorem cutoff_length_inequalities {i : W.Fam} (L : LargenessConditions W i) {A : ℕ} {x : ℝ} (hx : x ≤ A) :
    1 < W.X i ^ (1 / 2 : ℝ) ∧ 1 ≤ W.X i ^ ((A : ℝ) + 1) ∧
      W.X i ^ ((A : ℝ) + 1) < (W.X i ^ (1 / 2 : ℝ)) ^ (2 * A + 2 + 1) ∧
      x * ArtinGalois.A9.lX W i + 1 ≤ Real.log (W.X i ^ ((A : ℝ) + 1)) := by
  have hX0 : 0 < W.X i := zero_lt_one.trans L.X1
  refine ⟨Real.one_lt_rpow L.X1 (by norm_num), Real.one_le_rpow L.X1.le (by positivity), ?_, ?_⟩
  · rw [← Real.rpow_natCast (W.X i ^ (1 / 2 : ℝ)), ← Real.rpow_mul hX0.le]
    exact Real.rpow_lt_rpow_of_exponent_lt L.X1 (by push_cast; linarith)
  · rw [Real.log_rpow hX0]
    have := mul_le_mul_of_nonneg_right hx (zero_le_three.trans L.lX)
    show x * ArtinGalois.A9.lX W i + 1 ≤ ((A : ℝ) + 1) * ArtinGalois.A9.lX W i
    linarith [L.lX]

theorem coeff_zero_one {P : Places} {R : Type} [CommRing R] [Algebra ℂ R] (L : MvPowerSeries P.P R) :
    MvPowerSeries.coeff 0 (powerSeriesExp L) = 1 := by
  rw [ArtinGaloisProofs.FormalExponentialFacts.coeff_formalExp_eq_sum_range]
  simp [ArtinGaloisProofs.FormalExponentialFacts.dg]

theorem prod_mem (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (ax : W.Ax c) (i : W.Fam) (b : B.P → W.Pt i → ℂ) {Λ : ℝ}
    (hb : ∀ p, b p ∈ W.Len i Λ) (μ : B.P →₀ ℕ) :
    (μ.prod fun p j => b p ^ j) ∈ W.Len i (Λ ^ dgr μ) := by
  have hmul : ∀ l l' : ℝ, ∀ f ∈ W.Len i l, ∀ f' ∈ W.Len i l', f * f' ∈ W.Len i (l * l') := fun l l' f hf f' hf' =>
    ((((hP B c W ax.pl ax.a3).2 i).2.2.2.2.1 l f hf).2.2.2.2.2 l' f' hf').1
  have h1 : (1 : W.Pt i → ℂ) ∈ W.Len i 1 := by
    have := ArtinGaloisProofs.BiasLengthSymmetrySize.coeff_len hP ax i 0 (by simp)
    simpa [TowerWithFamilies.V, QuadraticExpSeries, coeff_zero_one, len] using this
  have hpow : ∀ p k, b p ^ k ∈ W.Len i (Λ ^ k) := fun p k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ ih _ (hb p)
  simp only [dgr, Finsupp.prod, Finsupp.sum]
  induction μ.support using Finset.induction_on with
  | empty => simpa using h1
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, pow_add]
    exact hmul _ _ _ (hpow p _) _ ih

theorem mono_shift (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (p : B.P) (u : ℂ) {σ : ℝ} (hu : u.re = σ) :
    ‖sh W.φ u p‖ = ‖sh W.φ (σ : ℂ) p‖ := by
  have hp0 : 0 < nm p := by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2]
  simp [sh, Complex.norm_natCast_cpow_of_pos hp0, hu]

theorem short (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) : ArtinGalois.A9.Short := by
  intro B c e₂ he₂
  obtain ⟨C, hC0, hC⟩ := beta_bound hT c e₂ he₂
  obtain ⟨⟨hM, hE, hP, hTr, -, -, -⟩, -, -, -, -, -, -⟩ := hT
  refine ⟨C * (2 * A₁ B + 2 : ℕ), fun W ax => ?_⟩
  obtain ⟨K, T₀, hK1, hK⟩ := hC B W ax
  refine ⟨(2 * K) ^ (2 * A₁ B + 2) * Real.exp 1, max T₀ (Real.exp 3), by positivity, fun i hTi x hx u hu => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨hmem, -, hsum⟩ := hK i hTi.1
  have L := lg ax i hTi.2
  obtain ⟨hZ, hY1, hYZ, hlog⟩ := cutoff_length_inequalities L (A := A₁ B) (x := (x : ℝ)) (by exact_mod_cast hx)
  set D := 2 * A₁ B + 2 with hD
  set Y := W.X i ^ ((A₁ B : ℝ) + 1) with hYdef
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hT0 : 0 < W.T i := by linarith [ax.T1 i]
  have hTC : 1 ≤ W.T i ^ C := Real.one_le_rpow (by linarith [ax.T1 i]) hC0
  have hKC : 1 ≤ K * W.T i ^ C := one_le_mul_of_one_le_of_one_le hK1 hTC
  have ed : W.T i ^ (C * (D : ℕ)) = (W.T i ^ C) ^ D := by rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
  have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  constructor
  · rw [ArtinGalois.A9.CutoffExpSeriesValue, act_eq hM ax i x hY0 hlog]
    refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_
    simp only [upTo, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    rw [ArtinGalois.A9.BiasedQuadraticExpSeries, show (fun (p : B.P) (z : W.Pt i) => mu p / (Real.sqrt (deg p) : ℂ) + ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) =
      fun p => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p + fun _ : W.Pt i => mu p / (Real.sqrt (deg p) : ℂ) from
        funext fun p => funext fun z => add_comm _ _, lq_split, MvPowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun y hy => ?_
    have hconst : MvPowerSeries.coeff y.2 (powerSeriesExp (lin (fun (p : B.P) (_ : W.Pt i) => mu p / (Real.sqrt (deg p) : ℂ)) +
        (1 / 2 : ℂ) • quad)) = fun _ : W.Pt i => MvPowerSeries.coeff y.2
          (powerSeriesExp (lin (fun p : B.P => mu p / (Real.sqrt (deg p) : ℂ)) + (1 / 2 : ℂ) • quad)) :=
      funext fun z => coeff_mexp_lin_add_quad_apply _ _ z _
    rw [hconst, coeff_mexp_lin_eq_smul_prod_pow]
    set k := MvPowerSeries.coeff y.2 (powerSeriesExp (lin (fun p : B.P => mu p / (Real.sqrt (deg p) : ℂ)) + (1 / 2 : ℂ) • quad))
    rw [show ((fact y.1 : ℂ)⁻¹ • y.1.prod fun p j => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ^ j) * (fun _ : W.Pt i => k) =
      (k * (fact y.1 : ℂ)⁻¹) • (y.1.prod fun p j => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ^ j) from
        funext fun z => by simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring]
    refine Submodule.smul_mem _ _ ?_
    by_cases hsup : ∀ p ∈ y.1.support, W.X i ^ (1 / 2 : ℝ) < nm p
    · refine ((hP B c W ax.pl ax.a3).2 i).2.1 ?_ (prod_mem hP ax i _ hmem y.1)
      have hy1 : (len y.1 : ℝ) ≤ Y := by
        refine le_trans ?_ hμ
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, ((hM B.toPlaces ax.pl).2.2.2.1 y.1 y.2).1, Nat.cast_mul]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _)
          (by exact_mod_cast ((hM B.toPlaces ax.pl).2.2.2.1 y.2 y.2).2.1)
      calc (K * W.T i ^ C) ^ dgr y.1 ≤ (K * W.T i ^ C) ^ D :=
            pow_le_pow_right₀ hKC (dgr_le_of_len_le hZ hYZ hy1 hsup)
        _ ≤ (2 * K) ^ D * Real.exp 1 * (W.T i ^ C) ^ D := by
            rw [mul_pow, mul_right_comm]
            refine le_trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith) D) (by positivity)) (le_mul_of_one_le_right (by positivity) e1)
        _ = _ := by rw [ed]
    · push Not at hsup
      obtain ⟨p, hp, hpZ⟩ := hsup
      rw [show (y.1.prod fun p j => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ^ j) = 0 from Finset.prod_eq_zero hp (by
        show ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ^ y.1 p = 0
        rw [show ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p = 0 from funext fun z => by simp only [ArtinGalois.LabelledConfigurationBounds.β, if_neg (not_lt.2 hpZ)]; rfl,
          zero_pow (Finsupp.mem_support_iff.1 hp)])]
      exact Submodule.zero_mem _
  · intro z z'
    rw [act_eq hM ax i x hY0 hlog, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    let d : B.P → ℂ := fun p => ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z'
    have he : ∀ μ, MvPowerSeries.coeff μ (powerSeriesExp (lin fun (p : B.P) (_ : W.Pt i) => d p)) z =
        MvPowerSeries.coeff μ (powerSeriesExp (lin d)) := fun μ => by
      have := coeff_mexp_lin_add_quad_apply (fun (p : B.P) (_ : W.Pt i) => d p) 0 z μ
      simpa only [zero_smul, add_zero] using this
    refine (Finset.sum_le_sum (g := fun μ => ‖mono (sh W.φ u) μ * MvPowerSeries.coeff μ (powerSeriesExp (lin d))‖) fun μ _ => ?_).trans ?_
    · rw [Pi.smul_apply, smul_eq_mul, he, mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_etaP_le_one_and_eq_zero i x _).1
    set F := (((hM B.toPlaces ax.pl).2.1 Y).1).toFinset with hF
    set Q := 2 * (K * W.T i ^ C) with hQ
    have hQ1 : 1 ≤ Q := by linarith
    let cw : B.P → ℝ := fun p => if p ∈ F then ‖sh W.φ u p * d p‖ / Q else 0
    have hcw0 : ∀ p, 0 ≤ cw p := fun p => by simp only [cw]; split <;> positivity
    have hout : ∀ p ∉ F, cw p = 0 := fun p hp => if_neg hp
    have hS : ∑' p, cw p ≤ 1 := by
      rw [tsum_eq_sum hout]
      simp only [cw]
      rw [Finset.sum_congr rfl fun p hp => if_pos hp, ← Finset.sum_div, div_le_one (by linarith)]
      refine (Finset.sum_le_sum (g := fun p => ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ +
          ‖sh W.φ (ArtinGalois.A9.σ W : ℂ) p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z'‖) fun p _ => ?_).trans ?_
      · simp only [d, norm_mul, mono_shift hM ax p u hu, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      · rw [Finset.sum_add_distrib, hQ, two_mul]
        exact add_le_add (hsum z F) (hsum z' F)
    refine (lin_sum_le hM ax.pl (sh W.φ u) d cw hQ1 hZ hYZ hcw0 (summable_of_ne_finset_zero hout) hS ?_ ?_ _
      (fun μ hμ => by simpa [upTo] using hμ)).trans (le_of_eq ?_)
    · intro p hp
      have hpF : p ∈ F := by simpa [hF] using hp
      simp only [cw, if_pos hpF]
      rw [mul_div_cancel₀ _ (by linarith)]
    · intro p hp
      simp only [d, ArtinGalois.LabelledConfigurationBounds.β, if_neg (not_lt.2 hp), sub_zero]
    · rw [ed, hQ, mul_pow, mul_pow, mul_pow]; ring

end ArtinGaloisProofs.A6Short
