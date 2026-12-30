import Gln.GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import Gln.GaussianModel.RankTwo.Automorphic.Primes.CorrelationResidues

noncomputable section
namespace FormsAsCovers.Close
open Filter Topology MeasureTheory Automorphic Automorphic.Primes
open Complex (I)
open GaussianFoundations.Ideles (DegOne)
variable {F : Type} [Field F] [NumberField F] {g h : DegOne F → ℂ} {r q : ℂ} {u : ℝ → ℂ}

def weight (v : DegOne F) : ℝ := Real.log (pnorm v.1) / pnorm v.1

theorem weight_nonneg (v : DegOne F) : 0 ≤ weight v := by unfold weight; positivity

def window (g : DegOne F → ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ := ∑' v, weight v * g v * u (Real.log (pnorm v.1) - x)

def Windows (g : DegOne F → ℂ) (r : ℂ) : Prop := ∀ ⦃u⦄, Continuous u → HasCompactSupport u → Tendsto (window g u) atTop (𝓝 (r * ∫ t, u t))

theorem tendsto_log : Tendsto (fun v : DegOne F => Real.log (pnorm v.1)) cofinite atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_atTop.2 fun x => (Subtype.val_injective.tendsto_cofinite.eventually (primes F x).eventually_cofinite_notMem).mono
    fun _ n => (not_le.1 (mt mem_primes.2 n)).le

theorem summable_window {𝕜 : Type} [RCLike 𝕜] {u : ℝ → 𝕜} (k : HasCompactSupport u) (g : DegOne F → 𝕜) (x : ℝ) :
    Summable fun v => g v * u (Real.log (pnorm v.1) - x) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at k
  exact summable_zero.congr_cofinite <| ((tendsto_atTop_add_const_right _ (-x) tendsto_log).eventually (atTop_le_cocompact k)).mono fun v e =>
    (mul_eq_zero_of_right _ e).symm

theorem window_add (k : HasCompactSupport u) (x) : window (fun v => g v + h v) u x = window g u x + window h u x := by
  simp only [window, mul_add, add_mul]; exact (summable_window k _ x).tsum_add (summable_window k _ x)

theorem window_mul (c x) : window (c * g ·) u x = c * window g u x := by
  simp only [window, ← tsum_mul_left]; congr! 2; ring

theorem eventually_window (k : HasCompactSupport u) {ι : Type} (ℓ : ι → ℝ) {P : ι → Prop} (e : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ x in atTop, ∀ i, P i ∨ u (ℓ i - x) = 0 := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at k
  filter_upwards [(eventually_all_finite (eventually_cofinite.1 e)).2 fun i _ =>
    (tendsto_atBot_add_const_left _ (ℓ i) tendsto_neg_atTop_atBot).eventually (atBot_le_cocompact k)] with x z i using or_iff_not_imp_left.2 (z i)

theorem window_congr (k : HasCompactSupport u) (e : ∀ᶠ v in cofinite, g v = h v) : window g u =ᶠ[atTop] window h u :=
  (eventually_window k (fun v : DegOne F => Real.log (pnorm v.1)) e).mono fun x z => tsum_congr fun v => by obtain e | e := z v <;> simp only [e, mul_zero]

namespace Windows

theorem add (a : Windows g r) (b : Windows h q) : Windows (fun v => g v + h v) (r + q) := fun u c k => by
  simpa only [← window_add k, add_mul] using (a c k).add (b c k)

theorem mul (a : Windows g r) (z : ℂ) : Windows (z * g ·) (z * r) := fun u c k => by
  simpa only [← window_mul, mul_assoc] using (a c k).const_mul z

theorem congr (a : Windows g r) (e : ∀ᶠ v in cofinite, g v = h v) (d : r = q) : Windows h q := fun u c k => d ▸ (a c k).congr' (window_congr k e)

end Windows

theorem windows_zero : Windows (fun _ : DegOne F => 0) 0 := fun u _ _ => by unfold window; simp

theorem tendsto_smooth {g : Place F → ℝ} {r : ℝ} (h : Mean (g ·) r) (p : ∀ v, 0 ≤ g v) {u : ℝ → ℝ} (c : Continuous u) (k : HasCompactSupport u) :
    Tendsto (fun x => ∑' v : DegOne F, weight v * g v * u (Real.log (pnorm v.1) - x)) atTop (𝓝 (r * ∫ t, u t)) :=
  (h.smooth p c k).congr fun x => ((Subtype.val_injective (p := fun v : Place F => (pnorm v).Prime)).tsum_eq
    fun v n => ⟨⟨v, by contrapose n; simp [primeWeight, n]⟩, rfl⟩).symm.trans (tsum_congr fun v => by simp only [primeWeight, v.2, weight, ite_true])

theorem windows_of_real {g : DegOne F → ℝ} {r : ℝ} (h : ∀ ⦃u : ℝ → ℝ⦄, Continuous u → HasCompactSupport u →
    Tendsto (fun x => ∑' v, weight v * g v * u (Real.log (pnorm v.1) - x)) atTop (𝓝 (r * ∫ t, u t))) : Windows (g ·) r := fun u c k => by
  have a : HasCompactSupport fun t => (u t).re := k.comp_left (g := Complex.re) rfl
  have b : HasCompactSupport fun t => (u t).im := k.comp_left (g := Complex.im) rfl
  have i : Integrable u := c.integrable_of_hasCompactSupport k
  refine Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.2 (.prodMk_nhds ?_ ?_)
  · have e : ∫ t, (u t).re = (∫ t, u t).re := integral_re i
    simpa [window, Complex.re_tsum (summable_window k _ _), e] using h (by fun_prop) a
  · have e : ∫ t, (u t).im = (∫ t, u t).im := integral_im i
    simpa [window, Complex.im_tsum (summable_window k _ _), e] using h (by fun_prop) b

theorem windows_of_mean {g : Place F → ℂ} (m : Mean g r) {C : ℝ} (le : ∀ v, ‖g v‖ ≤ C) : Windows (fun v : DegOne F => g v) r := by
  have pos {g : Place F → ℝ} {r : ℝ} (h : Mean (g ·) r) (p : ∀ v, 0 ≤ g v) := windows_of_real fun _ => tendsto_smooth h p
  have part (w : ℂ) (o : ‖w‖ = 1) := pos (g := fun v => (w * g v).re + C) (r := (w * r).re + C)
    (by simpa only [Complex.ofReal_add, mul_one] using (m.mul w).re.add (mean_one.mul C)) fun v => by
      have := (abs_le.1 (w * g v).abs_re_le_norm).1; rw [norm_mul, o] at this; linarith [le v]
  exact (((part 1 norm_one).add ((part (-I) (by simp)).mul I)).add ((pos (g := fun _ => 1) (r := 1) mean_one (by simp)).mul (-(1 + I) * C))).congr
    (.of_forall fun v => by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])

theorem Windows.cancel (a : Windows g r) {τ y : ℝ} (half : Complex.exp ((τ * y : ℝ) * I) = -1) (c : Continuous u) (k : HasCompactSupport u) :
    Tendsto (fun x => window (fun v => osc τ v.1 * g v) u x + window (fun v => osc τ v.1 * g v) u (x + y)) atTop (𝓝 0) := by
  let w t := Complex.exp ((τ * t : ℝ) * I) * u t
  have t := @a w (by fun_prop) k.mul_left
  have e x : window (fun v => osc τ v.1 * g v) u x = Complex.exp ((τ * x : ℝ) * I) * window g w x := by
    simp only [window, ← tsum_mul_left, w, osc_eq_exp_log_pnorm_mul_I, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub]; congr! 2; field_simp
  refine squeeze_zero_norm (fun x => le_of_eq ?_) (by simpa using (t.sub (t.comp (tendsto_atTop_add_const_right _ y tendsto_id))).norm)
  rw [e, e, mul_add τ, Complex.ofReal_add, add_mul, Complex.exp_add, half, mul_neg_one, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end FormsAsCovers.Close
