import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Intervals
import Gln.GaussianModel.Foundations.MotivesFromCodes

open NumberField Filter Matrix MeasureTheory Topology
open ModelCorollaries.Statement (HasMean)
open ModelCorollaries.Statement.SatoTateLaw₂ (mean_congr)
open GaussianFoundations.SlidingFunctions.Elliptic (integral_semicircle integral_uniform moments_semicircle)

noncomputable section
namespace GeneralLinearForms.Link.ST

namespace Circ
theorem trace_im {A : Matrix (Fin 2) (Fin 2) ℂ} (u : A ∈ unitaryGroup (Fin 2) ℂ) (d : A.det = 1) : A.trace.im = 0 := by
  have e : star A = A.adjugate := left_inv_eq_left_inv u.1 (by rw [adjugate_mul, d, one_smul])
  have := congrArg trace e
  rw [star_eq_conjTranspose, trace_conjTranspose, adjugate_fin_two, trace_fin_two_of, add_comm, ← trace_fin_two] at this
  exact Complex.conj_eq_iff_im.1 this

theorem trace_le {A : Matrix (Fin 2) (Fin 2) ℂ} (u : A ∈ unitaryGroup (Fin 2) ℂ) : |A.trace.re| ≤ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trace_fin_two]
  exact (norm_add_le_of_le (entry_norm_bound_of_unitary u 0 0) (entry_norm_bound_of_unitary u 1 1)).trans_eq one_add_one_eq_two

theorem integral_cos {h : ℝ → ℝ} (c : Continuous h) : ∫ θ, h (2 * Real.cos θ) ∂GaussianFoundations.EllipticCurves.semicircle = ∫ t in (-2)..2, h t * dens t := by
  have k := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := fun θ => 2 * Real.cos θ) (f' := fun θ => 2 * -Real.sin θ)
    (g := fun t => h t * dens t) (fun θ _ => (Real.hasDerivAt_cos θ).const_mul 2) (by fun_prop) (by fun_prop)
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at k
  rw [integral_semicircle, integral_uniform, intervalIntegral.integral_symm 2 (-2), ← k, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ m => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at m
  have s : √(4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    rw [← Real.sqrt_sq (x := 2 * Real.sin θ) (by have := Real.sin_nonneg_of_mem_Icc m; positivity)]
    congr 1
    linear_combination (-4) * Real.sin_sq_add_cos_sq θ
  simp only [Function.comp, dens, s]
  field_simp

theorem integral_abs {h : ℝ → ℝ} (c : Continuous h) : ∫ t in (-2)..2, h |t| * dens t = 2 * ∫ t in 0..2, h t * dens t := by
  have c' : Continuous fun t => h |t| * dens t := by fun_prop
  have k := intervalIntegral.integral_comp_neg (a := 0) (b := 2) fun t => h |t| * dens t
  rw [neg_zero] at k
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (c'.intervalIntegrable ..) (c'.intervalIntegrable ..), ← k, two_mul]
  congr 1 <;> refine intervalIntegral.integral_congr fun t m => ?_ <;> rw [Set.uIcc_of_le zero_le_two] at m <;> simp [dens, abs_of_nonneg m.1]

theorem exists_measure [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] :
    ∃ ν : Measure (specialUnitaryGroup (Fin 2) ℂ), ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν ∧
      ∀ h : ℝ → ℝ, Continuous h → ∫ s, h s.1.trace.re ∂ν = ∫ t in (-2)..2, h t * dens t := by
  obtain ⟨ν, _, e⟩ := GaussianFoundations.Fourth.first_example.haar
  have m : Measurable fun g : specialUnitaryGroup (Fin 2) ℂ => Real.arccos (g.1.trace.re / 2) :=
    (Real.continuous_arccos.comp (by fun_prop)).measurable
  refine ⟨ν, inferInstance, ⟨?_⟩, fun h c => ?_⟩
  · have := moments_semicircle.isProbability.measure_univ
    rwa [← e, Measure.map_apply m .univ] at this
  · rw [← integral_cos c, ← e, integral_map m.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    congr! 3 with s
    have := abs_le.1 (trace_le s.2.1)
    rw [Real.cos_arccos (by linarith) (by linarith)]
    ring

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

theorem mean_prod {β : J → NumberFieldPrime K → Multiset ℂ} (H : IsHaarEquidistributed (fun _ => 2) β) {ψ : ℂ → ℝ} (cψ : Continuous ψ) {z : J → NumberFieldPrime K → ℂ}
    (hz : ∀ᶠ v in cofinite, ∀ i, z i v ^ 2 = (β i v).prod) (inv : ∀ᶠ v in cofinite, ∀ i u, ψ (z i v * u) = ψ u)
    (h : J → ℝ → ℝ) (c : ∀ i, Continuous (h i)) :
    HasMean (fun v => ((∏ i, h i (ψ (β i v).sum) : ℝ) : ℂ)) ((∏ i, ∫ t in (-2)..2, h i (ψ t) * dens t : ℝ) : ℂ) := by
  borelize ↥(specialUnitaryGroup (Fin 2) ℂ)
  obtain ⟨ν, _, _, e⟩ := exists_measure
  have T : Test (fun _ : J => 2) fun a => ((∏ i, h i (ψ (a i).sum) : ℝ) : ℂ) := by
    unfold Test
    simp only [Finset.sum_map_val]
    fun_prop
  refine mean_of_sub (mean_congr (H (Measure.pi fun _ => ν) _ T z hz) (inv.mono fun v inv => ?_))
  congr 1
  have k (w : ℂ) (a : Multiset ℂ) : (a.map (w * ·)).sum = w * a.sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id']
  simp only [k, inv, ← trace_eq_sum_roots_charpoly]
  rw [integral_complex_ofReal, integral_fintype_prod_eq_prod (f := fun i (s : specialUnitaryGroup (Fin 2) ℂ) => h i (ψ s.1.trace))]
  refine congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
  rw [← e (fun t => h i (ψ t)) (by fun_prop)]
  exact congrArg _ (funext fun s => congrArg (fun u => h i (ψ u)) (Complex.ext rfl (trace_im s.2.1 s.2.2)))

theorem norm_sum_tw (a : NumberFieldPrime K → Multiset ℂ) (t : ℝ) (v) : ‖(tw a t v).sum‖ = ‖(a v).sum‖ := by
  rw [tw, Multiset.sum_map_mul_left, Multiset.map_id', norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem tw_zero (a : NumberFieldPrime K → Multiset ℂ) : tw a 0 = a := by ext1 v; simp [tw]
end Circ

open Circ in
theorem st_circles (J : Type) [Fintype J] (K : Type) [Field K] [NumberField K] : St_circles J K := by
  rintro α ⟨t, G, fin, ⟨_, g, eg, _⟩, big⟩ four apart
  obtain ⟨-, H⟩ := big four apart
  refine ⟨arc fun h c => ?_, fun one => ?_⟩
  · choose z hz using fun i v => IsAlgClosed.exists_pow_nat_eq (tw (α i) (t i) v).prod two_pos
    have := mean_prod (@H) continuous_norm (z := z) (.of_forall fun v i => hz i v) (eg.mono fun v eg i u => ?_) h c
    · simpa only [norm_sum_tw, Complex.norm_real, Real.norm_eq_abs, integral_abs (c _)] using this
    have k : ‖((g v).1 i).1.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary ((g v).1 i).2)
    rw [det_eq_prod_roots_charpoly, eg, ← hz, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at k
    rw [norm_mul, k, one_mul]
  · obtain rfl : t = fun _ => 0 := funext fun i => fin i ⟨1, one_pos, one.mono fun v e => by rw [e, one_pow]⟩
    simp only [tw_zero] at H eg
    refine ⟨?_, arc fun h c => ?_⟩
    · filter_upwards [one, eg] with v one eg i
      rw [← eg, ← trace_eq_sum_roots_charpoly]
      exact trace_im ((g v).1 i).2 (by rw [det_eq_prod_roots_charpoly, eg, one])
    · have := mean_prod (@H) Complex.continuous_re (z := fun _ _ => 1) (one.mono fun v e i => by rw [e, one_pow]) (.of_forall fun _ _ _ => by rw [one_mul]) h c
      simpa only [Complex.ofReal_re, one_mul] using this

end GeneralLinearForms.Link.ST
