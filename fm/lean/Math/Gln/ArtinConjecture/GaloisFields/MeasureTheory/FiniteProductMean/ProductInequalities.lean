import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct

theorem int_prod {V : Type} {G : V → Type} [∀ v, MeasurableSpace (G v)] (hμ : ∀ v, Measure (G v))
    [∀ v, IsProbabilityMeasure (hμ v)] (P : Finset V) (u : (v : V) → G v → ℂ) (hu : ∀ v, Measurable (u v)) :
    ∫ g, ∏ v ∈ P, u v (g v) ∂Measure.infinitePi hμ = ∏ v ∈ P, ∫ y, u v y ∂hμ v := by
  have e : (fun g : (v : V) → G v => ∏ v ∈ P, u v (g v)) =
      fun g => (fun y : (v : P) → G v => ∏ v : P, u v (y v)) (P.restrict g) := by
    funext g
    simp only [Finset.restrict]
    exact (Finset.prod_coe_sort P (fun v => u v (g v))).symm
  have hm : AEStronglyMeasurable (fun y : (v : P) → G v => ∏ v : P, u v (y v)) (Measure.pi fun v : P => hμ v) :=
    Measurable.aestronglyMeasurable (Finset.measurable_prod _ fun v _ => (hu v).comp (measurable_pi_apply v))
  rw [e]
  refine (integral_restrict_infinitePi hμ hm).trans ?_
  rw [integral_fintype_prod_eq_prod (fun (v : P) (y : G v) => u v y)]
  exact Finset.prod_coe_sort P (fun v => ∫ y, u v y ∂hμ v)

theorem bessel {α : Type} [MeasurableSpace α] (μ : Measure α) {ι : Type} (s : Finset ι) (e : ι → α → ℂ)
    (he : ∀ j, MemLp (e j) 2 μ) (hon : ∀ j k, ∫ x, conj (e j x) * e k x ∂μ = if j = k then 1 else 0)
    (f : α → ℂ) (hf : MemLp f 2 μ) :
    ∑ j ∈ s, ‖∫ x, conj (e j x) * f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let E : ι → Lp ℂ 2 μ := fun j => (he j).toLp (e j)
  have hin : ∀ (a b : α → ℂ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      inner ℂ (ha.toLp a) (hb.toLp b) = ∫ x, conj (a x) * b x ∂μ := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hE : Orthonormal ℂ E := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [hin _ _ (he j) (he k), hon]
  have hb := hE.sum_inner_products_le (s := s) (hf.toLp f)
  simp only [E, hin _ _ (he _) hf] at hb
  have hn : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hin]
    have e2 : (fun x => conj (f x) * f x) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      funext x; rw [conj_mul']; push_cast; ring
    rw [e2, integral_complex_ofReal]
    simp
  linarith [hb, hn]

theorem cs_bound {τ : Type} (s : Finset τ) (a b : τ → ℂ) (w : τ → ℝ) (hw : ∀ t, 0 < w t) (L A B : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ s, b t ≠ 0 → w t ≤ L ^ 2) (hA : ∑ t ∈ s, ‖a t‖ ^ 2 / w t ≤ A) (hB : ∑ t ∈ s, ‖b t‖ ^ 2 ≤ B) :
    ‖∑ t ∈ s, a t * b t‖ ≤ L * Real.sqrt A * Real.sqrt B := by
  have h1 : ∀ t ∈ s, ‖a t * b t‖ ≤ L * ((‖a t‖ / Real.sqrt (w t)) * ‖b t‖) := by
    intro t ht
    rw [norm_mul]
    by_cases hb : b t = 0
    · simp [hb]
    · have hs : Real.sqrt (w t) ≤ L := by
        rw [show L = Real.sqrt (L ^ 2) from (Real.sqrt_sq hL0).symm]
        exact Real.sqrt_le_sqrt (hL t ht hb)
      have hsp : 0 < Real.sqrt (w t) := Real.sqrt_pos.2 (hw t)
      have e : ‖a t‖ * ‖b t‖ = (‖a t‖ / Real.sqrt (w t)) * ‖b t‖ * Real.sqrt (w t) := by
        field_simp
      rw [e]
      have h0 : 0 ≤ (‖a t‖ / Real.sqrt (w t)) * ‖b t‖ := by positivity
      nlinarith
  have h2 : ∑ t ∈ s, (‖a t‖ / Real.sqrt (w t)) ^ 2 = ∑ t ∈ s, ‖a t‖ ^ 2 / w t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [div_pow, Real.sq_sqrt (hw t).le]
  calc ‖∑ t ∈ s, a t * b t‖ ≤ ∑ t ∈ s, ‖a t * b t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s, L * ((‖a t‖ / Real.sqrt (w t)) * ‖b t‖) := Finset.sum_le_sum h1
    _ = L * ∑ t ∈ s, (‖a t‖ / Real.sqrt (w t)) * ‖b t‖ := by rw [Finset.mul_sum]
    _ ≤ L * (Real.sqrt (∑ t ∈ s, (‖a t‖ / Real.sqrt (w t)) ^ 2) * Real.sqrt (∑ t ∈ s, ‖b t‖ ^ 2)) := by
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ L * (Real.sqrt A * Real.sqrt B) := by
        rw [h2]
        gcongr
    _ = L * Real.sqrt A * Real.sqrt B := by ring

theorem prod_le_exp {τ : Type} (s : Finset τ) (x : τ → ℝ) (hx : ∀ t ∈ s, 0 ≤ 1 + x t) :
    ∏ t ∈ s, (1 + x t) ≤ Real.exp (∑ t ∈ s, x t) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ hx fun t _ => ?_
  linarith [Real.add_one_le_exp (x t)]
end ArtinGaloisProofs.FinitePlacesProduct
