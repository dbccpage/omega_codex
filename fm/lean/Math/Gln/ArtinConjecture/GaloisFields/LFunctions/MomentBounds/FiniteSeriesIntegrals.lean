import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.TameData
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

section general
variable {B : Places} (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {m : Measure U}

theorem measurable_mono {a : U → B.P → ℂ} (ha : ∀ p, Measurable fun u => a u p) (μ : B.P →₀ ℕ) :
    Measurable fun u => mono (a u) μ := by
  unfold mono Finsupp.prod
  exact Finset.measurable_prod _ fun p _ => (ha p).pow_const _

theorem norm_mono_le {a : B.P → ℂ} {b : B.P → ℝ} (h : ∀ p, ‖a p‖ ≤ b p) (μ : B.P →₀ ℕ) :
    ‖mono a μ‖ ≤ ‖mono (fun p => (b p : ℂ)) μ‖ := by
  simp only [mono, Finsupp.prod, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((h p).trans (le_abs_self _)) _

include hM hB in
theorem eval_series {G : U → ℂ} (hG : Integrable G m) {a : U → B.P → ℂ}
    (ha : ∀ p, Measurable fun u => a u p) {Y : ℝ} (hY : ∀ u, Sup Y (a u)) {K : ℝ}
    (hK : ∀ u p, ‖a u p‖ ≤ K) (v : (B.P →₀ ℕ) → ℂ)
    (hv : ∀ b : B.P → ℂ, (Function.support b).Finite → Summable fun μ => ‖mono b μ * v μ‖)
    {L : ℝ} (hL : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) :
    ∑ᶠ μ : B.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) * v μ =
      ∫ u, G u * ∑' μ : B.P →₀ ℕ, mono (a u) μ * v μ ∂m := by
  haveI := countable_P hB
  set b : B.P → ℂ := fun p => if (nm p : ℝ) ≤ Y then (K : ℂ) else 0 with hb
  have hbf : (Function.support b).Finite :=
    (finite_setOf_nm_le hM hB Y).subset fun p hp => by
      by_contra h
      exact hp (if_neg (show ¬ (nm p : ℝ) ≤ Y from h))
  have hs := hv b hbf
  have hab : ∀ u μ, ‖mono (a u) μ * v μ‖ ≤ ‖mono b μ * v μ‖ := by
    intro u μ
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_mono_le (b := fun p => if (nm p : ℝ) ≤ Y then K else 0) (fun p => ?_) μ).trans_eq ?_
    · split_ifs with h
      · exact hK u p
      · rw [hY u p (not_le.1 h), norm_zero]
    · simp only [hb, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have H := hasSum_integral_of_dominated_convergence (μ := m)
    (F := fun μ u => G u * (mono (a u) μ * v μ))
    (f := fun u => G u * ∑' μ, mono (a u) μ * v μ) (fun μ u => ‖G u‖ * ‖mono b μ * v μ‖)
    (fun μ => hG.1.mul ((measurable_mono ha μ).mul_const _).aestronglyMeasurable)
    (fun μ => ae_of_all _ fun u => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hab u μ) (norm_nonneg _))
    (ae_of_all _ fun u => hs.mul_left _) (by
      simp_rw [tsum_mul_left]; exact hG.norm.mul_const _)
    (ae_of_all _ fun u => (Summable.of_norm_bounded hs (hab u)).hasSum.mul_left _)
  rw [← H.tsum_eq, tsum_eq_finsum]
  · refine finsum_congr fun μ => ?_
    rw [← integral_mul_const]
    simp only [mul_assoc]
  · refine ((hM B hB).2.1 L).2.subset fun μ hμ => ?_
    by_contra h
    refine hμ ?_
    simp only [← mul_assoc, integral_mul_const]
    rw [hL μ (not_le.1 h), zero_mul]

abbrev Spn (Gen : ℝ → Set (U → ℂ)) (x : ℝ) : Submodule ℂ (U → ℂ) := Submodule.span ℂ (Gen x)

structure Grd (Gen : ℝ → Set (U → ℂ)) : Prop where
  one : (1 : U → ℂ) ∈ Gen 0
  mul : ∀ x y f g, f ∈ Gen x → g ∈ Gen y → f * g ∈ Gen (x + y)

variable {Gen : ℝ → Set (U → ℂ)}

omit [MeasurableSpace U] in
theorem Grd.mul' (h : Grd Gen) {x y : ℝ} {f g : U → ℂ} (hf : f ∈ Spn Gen x) (hg : g ∈ Spn Gen y) :
    f * g ∈ Spn Gen (x + y) := by
  have h1 : f * g ∈ Spn Gen x * Spn Gen y := Submodule.mul_mem_mul hf hg
  rw [Spn, Spn, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact h.mul x y f g hf hg

include hM hB in
omit [MeasurableSpace U] in
theorem Grd.mono_mem (h : Grd Gen) (l : U → B.P → ℂ) (w : B.P → ℝ)
    (hl : ∀ p, (fun u => l u p) ∈ Spn Gen (w p)) (μ : B.P →₀ ℕ) :
    (fun u => mono (l u) μ) ∈ Spn Gen (μ.sum fun p k => (k : ℝ) * w p) := by
  induction μ using Finsupp.induction with
  | zero =>
    simp only [mono, Finsupp.prod_zero_index, Finsupp.sum_zero_index]
    exact Submodule.subset_span h.one
  | single_add p k μ hp hk ih =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
      Finsupp.sum_single_index (by simp),
      show (fun u => mono (l u) (Finsupp.single p k + μ)) =
        (fun u => l u p) ^ k * (fun u => mono (l u) μ) from funext fun u => by
          rw [mono_add hM hB]; simp [mono]]
    refine h.mul' ?_ ih
    clear hk ih hp
    induction k with
    | zero => simpa using Submodule.subset_span h.one
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℝ) * w p = k * w p + w p by push_cast; ring]
      exact h.mul' ih (hl p)

include hM hB in
theorem log_len (μ : B.P →₀ ℕ) :
    (μ.sum fun p k => (k : ℝ) * Real.log (nm p)) = Real.log (len μ) := by
  simp only [len, Finsupp.sum, Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod]
  · simp
  · intro p _
    have := two_le_placeNorm₂ hM hB p
    have : (0 : ℝ) < nm p := by exact_mod_cast (by omega : 0 < nm p)
    positivity

theorem Spn.zero {G : U → ℂ} {x : ℝ}
    (h : ∀ f ∈ Gen x, Integrable (fun u => G u * f u) m ∧ ∫ u, G u * f u ∂m = 0)
    {f : U → ℂ} (hf : f ∈ Spn Gen x) :
    Integrable (fun u => G u * f u) m ∧ ∫ u, G u * f u ∂m = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => simp
  | add f g _ _ a b =>
    simp only [Pi.add_apply, mul_add]
    exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, a.2, b.2, add_zero]⟩
  | smul s f _ a =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ s]
    exact ⟨a.1.const_mul s, by rw [integral_const_mul, a.2, mul_zero]⟩

include hM hB in
theorem Grd.vanish (h : Grd Gen) {G : U → ℂ} (hG : Integrable G m) {Λ x : ℝ} (hx : Λ < x)
    (hgen : ∀ y, Λ < y → ∀ g ∈ Gen y, Integrable (fun u => G u * g u) m ∧ ∫ u, G u * g u ∂m = 0)
    {f : U → ℂ} (hf : f ∈ Spn Gen x) (hfm : Measurable f) {C : ℝ} (hfb : ∀ u, ‖f u‖ ≤ C)
    (l : U → B.P → ℂ) (hlm : ∀ p, Measurable fun u => l u p) (hl : ∀ p, (fun u => l u p) ∈ Spn Gen 0)
    (b : B.P → ℝ) (hlb : ∀ u p, ‖l u p‖ ≤ b p) (hb : Summable fun p => ‖(b p : ℂ)‖) :
    ∫ u, G u * f u * exp (∑' p, l u p) ∂m = 0 := by
  haveI := countable_P hB
  have hexp := ((hM B hB).2.2.2.2.2.2.2 (fun p => (b p : ℂ)) hb).2
  have hls : ∀ u, Summable fun p => ‖l u p‖ := fun u =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (hlb u p).trans ((le_abs_self _).trans_eq (by simp))) hb
  have hGf : Integrable (fun u => G u * f u) m := hG.mul_bdd hfm.aestronglyMeasurable (ae_of_all _ hfb)
  have H := hasSum_integral_of_dominated_convergence (μ := m)
    (F := fun μ u => G u * f u * (mono (l u) μ / (fact μ : ℂ)))
    (f := fun u => G u * f u * exp (∑' p, l u p))
    (fun μ u => ‖G u * f u‖ * (‖mono (fun p => (b p : ℂ)) μ‖ / (fact μ : ℝ)))
    (fun μ => hGf.1.mul ((measurable_mono hlm μ).div_const _).aestronglyMeasurable)
    (fun μ => ae_of_all _ fun u => by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      gcongr
      exact norm_mono_le (hlb u) μ)
    (ae_of_all _ fun u => hexp.summable.mul_left _)
    (by simp_rw [tsum_mul_left]; exact hGf.norm.mul_const _)
    (ae_of_all _ fun u => (((hM B hB).2.2.2.2.2.2.2 (l u) (hls u)).1).mul_left _)
  refine H.unique ?_
  convert hasSum_zero with μ
  have m0 := h.mono_mem hM hB l (fun _ => 0) hl μ
  simp only [mul_zero, Finsupp.sum, Finset.sum_const_zero] at m0
  have := Spn.zero (G := G) (x := x) (hgen x hx) (by simpa using h.mul' hf m0)
  simp only [Pi.mul_apply] at this
  calc _ = ∫ u, G u * (f u * mono (l u) μ) / (fact μ : ℂ) ∂m := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        ring
    _ = 0 := by rw [integral_div, this.2, zero_div]

end general

section coeff
variable {B : Places}

theorem algHom_coeff_mexp {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (φ : R →ₐ[ℂ] R') (L : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    φ (MvPowerSeries.coeff (R := R) μ (powerSeriesExp L)) =
      MvPowerSeries.coeff (R := R') μ (powerSeriesExp (MvPowerSeries.map φ.toRingHom L)) := by
  simp only [MvPowerSeries.coeff_apply, powerSeriesExp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← map_pow]
  rfl

theorem coeff_mexp_rescale (a : B.P → ℂ) (L : MvPowerSeries B.P ℂ) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp (MvPowerSeries.rescale a L)) =
      mono a μ * MvPowerSeries.coeff μ (powerSeriesExp L) := by
  simp only [MvPowerSeries.coeff_apply, powerSeriesExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow]
  have e := MvPowerSeries.coeff_rescale (L ^ k) a μ
  simp only [MvPowerSeries.coeff_apply] at e
  rw [e, smul_eq_mul, smul_eq_mul]
  simp only [mono, MvPowerSeries.coeff_apply]
  ring

theorem mono_mul (a b : B.P → ℂ) (μ : B.P →₀ ℕ) : mono (a * b) μ = mono a μ * mono b μ := by
  simp [mono, mul_pow, Finsupp.prod_mul]

theorem inv_coeff (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity) {X : Type} (l : B.P → X → ℂ) (z : X) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp (R := X → ℂ) (-(lin l - (1 / 2 : ℂ) • quad))) z =
      mono (fun _ => I) μ * MvPowerSeries.coeff μ (QuadraticExpSeries fun p => I * l p z) := by
  have e := algHom_coeff_mexp (Pi.evalAlgHom ℂ (fun _ : X => ℂ) z) (-(lin l - (1 / 2 : ℂ) • quad)) μ
  refine e.trans ?_
  rw [QuadraticExpSeries, ← coeff_mexp_rescale]
  refine congrArg _ (congrArg powerSeriesExp ?_)
  ext ν
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale]
  change (-((lin l ν : X → ℂ) - ((1 / 2 : ℂ) • (quad ν : X → ℂ)))) z = mono (fun _ => I) ν *
    (lin (fun p => I * l p z) ν - (1 / 2 : ℂ) * quad ν)
  simp only [lin, quad, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, neg_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [h, show mono (fun _ => I) (Finsupp.single p 1) = I by simp [mono]]
      linear_combination (-l p z) * Complex.I_mul_I
    · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · have e1 : ∀ q : B.P, mono (fun _ => I) (Finsupp.single q 1) = I := fun q => by simp [mono]
      rw [h, mono_add hM hB, e1 p, e1 (bar p)]
      simp only [Pi.one_apply]
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    · simp

theorem inv_eval (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hB : B.HasBoundedNormMultiplicity) {X : Type} (l : B.P → X → ℂ) (z : X)
    (a : B.P → ℂ) (ha : (Function.support a).Finite) :
    HasSum (fun μ : B.P →₀ ℕ => mono a μ *
        MvPowerSeries.coeff μ (powerSeriesExp (R := X → ℂ) (-(lin l - (1 / 2 : ℂ) • quad))) z)
      (exp (-(∑' p, a p * l p z) + pr a a / 2)) ∧
    Summable fun μ : B.P →₀ ℕ =>
      ‖mono a μ * MvPowerSeries.coeff μ (powerSeriesExp (R := X → ℂ) (-(lin l - (1 / 2 : ℂ) • quad))) z‖ := by
  set a' : B.P → ℂ := fun p => I * a p with ha'
  have H := h31 B hB (fun p => I * l p z) a' (ha.subset fun p hp => by simpa [ha'] using hp)
  have ef : (fun μ : B.P →₀ ℕ => mono a μ *
        MvPowerSeries.coeff μ (powerSeriesExp (R := X → ℂ) (-(lin l - (1 / 2 : ℂ) • quad))) z) =
      fun μ : B.P →₀ ℕ => mono a' μ * MvPowerSeries.coeff μ (QuadraticExpSeries fun p => I * l p z) := by
    funext μ
    rw [inv_coeff hM hB, show a' = (fun _ => I) * a from rfl, mono_mul]; ring
  have ee : (∑' p, a' p * (I * l p z)) - pr a' a' / 2 = -(∑' p, a p * l p z) + pr a a / 2 := by
    simp only [pr, ha', ← tsum_neg]
    rw [show (fun p => I * a p * (I * l p z)) = fun p => -(a p * l p z) from
        funext fun p => by linear_combination (a p * l p z) * Complex.I_mul_I,
      show (fun p => I * a p * (I * a (bar p))) = fun p => -(a p * a (bar p)) from
        funext fun p => by linear_combination (a p * a (bar p)) * Complex.I_mul_I]
    rw [tsum_neg, tsum_neg]
    ring
  rw [ee] at H
  refine ⟨by rw [ef]; exact H.1, ?_⟩
  rw [funext fun μ => congrArg norm (congrFun ef μ)]
  exact H.2

end coeff
end ArtinGaloisProofs.CutoffMomentBound
