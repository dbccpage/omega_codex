import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]

theorem ultrametric_norm_tsum_le_of_forall_le {f : ℕ → Cp} (hf : Summable f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ‖f n‖ ≤ B) : ‖∑' n, f n‖ ≤ B := by
  have ht := hf.hasSum.tendsto_sum_nat
  refine le_of_tendsto' ht.norm fun n => ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => h i

theorem norm_pow_div_factorial_le_div_radius_pow (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (x : Cp) (n : ℕ) :
    ‖x ^ n / (n.factorial : Cp)‖ ≤ (‖x‖ / expConvergenceRadius p) ^ n := by
  rw [norm_div, norm_pow, div_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    (pow_pos (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1 (p := p)) _)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma2 hpC n)

theorem summable_norm_pow_div_factorial_of_lt_radius (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    Summable fun n : ℕ => ‖x ^ n / (n.factorial : Cp)‖ := by
  have hom := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1 (p := p)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_pow_div_factorial_le_div_radius_pow hpC x)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hom.le) ?_)
  rwa [div_lt_one hom]

theorem summable_pow_div_factorial_of_lt_radius (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    Summable fun n : ℕ => x ^ n / (n.factorial : Cp) :=
  (summable_norm_pow_div_factorial_of_lt_radius hpC hx).of_norm

theorem normedFieldExpSeries_add (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x y : Cp} (hx : ‖x‖ < expConvergenceRadius p)
    (hy : ‖y‖ < expConvergenceRadius p) : normedFieldExpSeries (x + y) = normedFieldExpSeries x * normedFieldExpSeries y := by
  unfold normedFieldExpSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_pow_div_factorial_of_lt_radius hpC hx)
    (summable_norm_pow_div_factorial_of_lt_radius hpC hy)]
  congr 1
  funext n
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_binom x y n

theorem normedFieldExpSeries_zero : normedFieldExpSeries (0 : Cp) = 1 := by
  unfold normedFieldExpSeries
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem norm_normedFieldExpSeries_sub_one_lt_one (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    ‖normedFieldExpSeries x - 1‖ < 1 := by
  have hom := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1 (p := p)
  have hq0 : 0 ≤ ‖x‖ / expConvergenceRadius p := div_nonneg (norm_nonneg _) hom.le
  have hq1 : ‖x‖ / expConvergenceRadius p < 1 := by rwa [div_lt_one hom]
  set f : ℕ → Cp := fun n => x ^ n / (n.factorial : Cp) with hfdef
  have hs : Summable f := summable_pow_div_factorial_of_lt_radius hpC hx
  have hs1 : Summable fun n => f (n + 1) := hs.comp_injective (add_left_injective 1)
  have hsplit : normedFieldExpSeries x = f 0 + ∑' n : ℕ, f (n + 1) := hs.tsum_eq_zero_add
  have hf0 : f 0 = 1 := by
    rw [hfdef]
    dsimp only
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [hsplit, hf0, add_sub_cancel_left]
  refine lt_of_le_of_lt (ultrametric_norm_tsum_le_of_forall_le hs1 hq0 fun n => ?_) hq1
  refine (norm_pow_div_factorial_le_div_radius_pow hpC x (n + 1)).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_left hq0 (pow_le_one₀ hq0 hq1.le)

theorem norm_normedFieldExpSeries (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    ‖normedFieldExpSeries x‖ = 1 := by
  have h1 := norm_normedFieldExpSeries_sub_one_lt_one hpC hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (normedFieldExpSeries x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h1.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (normedFieldExpSeries x) (1 - normedFieldExpSeries x)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd this (not_le.2 (max_lt hlt h1))

theorem normedFieldExpSeries_mem_closed_subfield (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (F : Subfield Cp) (hF : IsClosed (F : Set Cp))
    {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) (hxF : x ∈ F) : normedFieldExpSeries x ∈ F := by
  have ht := (summable_pow_div_factorial_of_lt_radius hpC hx).hasSum.tendsto_sum_nat
  refine hF.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
  exact sum_mem fun i _ => div_mem (pow_mem hxF _) (natCast_mem F _)

theorem normedFieldExpSeries_mul_neg (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    normedFieldExpSeries x * normedFieldExpSeries (-x) = 1 := by
  rw [← normedFieldExpSeries_add hpC hx (by rwa [norm_neg]), add_neg_cancel, normedFieldExpSeries_zero]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
