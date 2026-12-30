import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.PolarSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.IntegralityStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem tendsto_norm_cofinite_of_dominated {ι : Type} {H : ι → ℕ → ℂ_[l]} {w : ι → ℝ}
    (hw : Tendsto w cofinite (nhds 0)) (hH : ∀ i n, ‖H i n‖ ≤ w i) (h0 : ∀ i, Tendsto (H i) atTop (nhds 0)) :
    Tendsto (fun p : ι × ℕ => ‖H p.1 p.2‖) cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hI : {i | ¬ w i < ε}.Finite := by
    have := (Metric.tendsto_nhds.1 hw) ε hε
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun i hi => ?_
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hi ⊢
    intro h; exact hi (lt_of_abs_lt h)
  have hS : ∀ i, {n | ¬ ‖H i n‖ < ε}.Finite := fun i => by
    have := (Metric.tendsto_nhds.1 ((tendsto_zero_iff_norm_tendsto_zero.1 (h0 i)))) ε hε
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at this
    refine this.subset fun n hn => ?_
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_norm] at hn ⊢
    exact hn
  rw [Filter.eventually_cofinite]
  refine (hI.biUnion fun i _ => (Set.finite_singleton i).prod (hS i)).subset fun p hp => ?_
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_norm] at hp
  refine Set.mem_biUnion (x := p.1) ?_ ⟨rfl, ?_⟩
  · intro h; exact hp (lt_of_le_of_lt (hH _ _) h)
  · exact hp

variable {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) [IsUltrametricDist K] [CompleteSpace K]

theorem tsum_tateSeriesEval (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {ι : Type} {H : ι → ℕ → ℂ_[l]} {w : ι → ℝ}
    (hw : Tendsto w cofinite (nhds 0)) (hH : ∀ i n, ‖H i n‖ ≤ w i) (h0 : ∀ i, Tendsto (H i) atTop (nhds 0)) :
    Summable (fun i => TateSeriesEval L z (H i)) ∧ Tendsto (fun n => ∑' i, H i n) atTop (nhds 0) ∧
      ∑' i, TateSeriesEval L z (H i) = TateSeriesEval L z (fun n => ∑' i, H i n) := by
  have hp := tendsto_norm_cofinite_of_dominated hw hH h0
  have hF : Summable (Function.uncurry fun i n => L.c (H i n) * z ^ n) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    refine squeeze_zero_norm (fun p => ?_) hp
    exact norm_const_mul_pow_le L h1 hz (H p.1) p.2
  have hcol : ∀ n, Summable fun i => H i n := fun n => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    refine squeeze_zero_norm (fun i => hH i n) hw
  have hwn : ∀ i, 0 ≤ w i := fun i => (norm_nonneg _).trans (hH i 0)
  refine ⟨hF.prod, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hI : {i | ¬ w i < ε / 2}.Finite := by
      have := (Metric.tendsto_nhds.1 hw) (ε / 2) (by linarith)
      rw [Filter.eventually_cofinite] at this
      refine this.subset fun i hi => ?_
      simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hi ⊢
      intro h; exact hi (lt_of_abs_lt h)
    have hev : ∀ᶠ n in atTop, ∀ i ∈ {i | ¬ w i < ε / 2}, ‖H i n‖ < ε / 2 :=
      (hI.eventually_all).2 fun i _ =>
        (tendsto_zero_iff_norm_tendsto_zero.1 (h0 i)).eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)
      fun i => ?_) (by linarith)
    by_cases hi : w i < ε / 2
    · exact (hH i n).trans hi.le
    · exact (hN n hn i hi).le
  · unfold TateSeriesEval
    rw [← hF.tsum_comm]
    congr 1; funext n
    have hc : Continuous L.c := AddMonoidHomClass.continuous_of_bound L.c 1 fun s => by
      rw [one_mul]; exact norm_laurent_const_le₃ L s
    have := (((hcol n).hasSum.map L.c hc).mul_right (z ^ n)).tsum_eq
    simpa [Function.comp_def] using this
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem eq_sum_tateSeriesEval_of_denominator {N : ℕ} {e : Fin N → F}
    (hrep : ∀ a ∈ IntegralOverChart b M.t, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s)
    {a : F} {d : Polynomial b.O} (hd : d.map b.r = 1) (ha : d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a ∈ IntegralOverChart b M.t) :
    ∃ h : Fin N → PowerSeries ℂ_[l], (∀ s n, ‖PowerSeries.coeff n (h s)‖ ≤ 1) ∧
      (∀ s, Tendsto (fun n => PowerSeries.coeff n (h s)) atTop (nhds 0)) ∧
      X.ex a = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n (h s)) * X.ex (e s) := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have h1K : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hz := norm_ex_t_le_one X
  obtain ⟨h', k₀, -, hb', ht', he'⟩ := integral_eq_sum_tateSeriesEval_mul X hrep ha
  set Dj := d.map (IntegralConstantEmbedding b) with hDj
  obtain ⟨hdh0, hdhn⟩ := norm_coeff_map_lt_one_of_map_eq_one b d hd
  obtain ⟨hinv1, -, hinvb, hinvt⟩ := inv_polynomial_coeff_mem_and_tendsto_zero (⊤ : IntermediateField ℚ_[l] ℂ_[l]) Dj
    (fun n => IntermediateField.mem_top) hdh0 hdhn
  set u : PowerSeries ℂ_[l] := (Dj : PowerSeries ℂ_[l])⁻¹ with hu
  refine ⟨fun s => u * h' s, fun s n => ?_, fun s => tendsto_coeff_mul_zero hinvt (ht' s), ?_⟩
  · simpa using norm_coeff_mul_le₂ zero_le_one zero_le_one hinvb (hb' s) n
  have hT1 : TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n u) *
      X.ex (d.eval₂ (ArtinSchreierPicard.up b.O) M.t) = 1 := by
    rw [← series_eval_polynomial_eq_ex X d M.t, tateSeriesEval_mul C.toLr h1K hz hinvt (tendsto_coeff_coe_polynomial_zero _), mul_comm u, hu,
      hinv1, tateSeriesEval_one]
  calc X.ex a = TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n u) *
        X.ex (d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a) := by rw [map_mul, ← mul_assoc, hT1, one_mul]
    _ = _ := by
      rw [he', Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, tateSeriesEval_mul C.toLr h1K hz hinvt (ht' s)]
end
end PadicSections.G.LocalCurveModels
