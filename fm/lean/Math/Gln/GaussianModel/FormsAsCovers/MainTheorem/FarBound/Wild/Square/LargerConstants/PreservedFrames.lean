import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SingleVector
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Large

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open FormsAsCovers.Blur.True (Close)
open FormsAsCovers.Blur.ModuleRanks.Models (exists_sum)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {k F P : Type} [OpField k] [OpField F] [Consts k F] [Serves k F] {ε : ℝ}

open Diagonal.True in
theorem exists_frame {S : Set F} (q : 0 < ε) (h : ∃ (A : Set F) (n : ℕ), A.Finite ∧ 0 < n ∧ Close k (ε / 5) n A ∅ ∧ 1 - ε / 5 ≤ excess k n A ∅ ∧
    Close k (ε / 5) (n * (ε / 5)) (tens S A) (od '' A)) : ∃ (p : k) (z : F), IsFrame ε p z ∧ ∀ s ∈ S, ∃ Φ, error (emb k F).toRingHom ‖p‖ (od z) (ev s) Φ ≤ ε := by
  obtain ⟨A, n, f, p, few, many, near⟩ := h
  obtain ⟨z, m, c, rich⟩ := exists_vector f p few
  have e := (corner_spec (K := k) (n := n)).2
  have p : (0 : ℝ) < n := mod_cast p
  refine ⟨od (corner k n), z, ⟨by rw [norm_hom, e]; positivity, by simpa using Blur.ModuleRanks.Models.dvd_of_span m, fun a => (rich n p a).trans' ?_⟩, fun s i => ?_⟩
  · rw [norm_hom, e, ← sub_div, inv_mul_eq_div]; gcongr ?_ / _; linarith
  obtain ⟨g, assoc⟩ := exists_assoc
  have mid : Close k (ε / 5 / n) (n * (ε / 5) / n) {ev s * od z} (od '' tens A {emb k F (corner k n)}) := by
    refine ((close_cut near n).copy g).imp_right (.imp fun y => .imp_right (le_trans (Rk.mono (span_le.2 ?_) (le_of_eq ?_))))
    · refine singleton_subset_iff.2 (mul_oddEmbedding_mem_of_mem_span (tens_subset.2 ?_) m)
      exact fun a j b l => subset_span ⟨_, mul_mem_tens (mul_mem_tens i j) l, by simp only [map_mul, smul_mul', assoc, mul_assoc]⟩
    · simp only [tens_eq, image2_singleton_right, image_image, map_mul, smul_mul', assoc]
  have last : Close k (ε / 5 / n) 0 (od '' tens A {emb k F (corner k n)}) (range fun _ : Unit => od z) := by
    obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd ((finite_tens f (finite_singleton (emb k F (corner k n)))).insert z).countable
    rw [forall_mem_insert] at e
    simpa only [range_const, image_singleton, ← e.1, ← image_congr e.2] using! c.copy g
  obtain ⟨a, Φ, small, l⟩ := exists_sum (r' := 2 * (ε / 5)) (mid.trans last) (by rw [mul_div_cancel_left₀ _ p.ne']; linarith)
  obtain ⟨w, reg⟩ := OpField.regular a
  refine ⟨Φ (), (weight_le (w * a)).trans ?_⟩
  rw [Fintype.sum_unique] at l
  replace l := (rank_mul_le_left _ (emb k F (1 - w * a))).trans l
  rw [sub_right_comm, sub_mul, mul_assoc (_ * _), ← map_mul, mul_one_sub, ← mul_assoc a, reg, sub_self, map_zero, mul_zero, sub_zero, map_sub, map_one, mul_one_sub] at l
  grw [OpHom.coe_toRingHom, l, rank_quasi_mul reg, small, abs_norm, norm_hom, e]
  field_simp; norm_num

open Grand.Limit Model Diagonal.Seeds

variable [Divisors P] {d : ℕ} [NeZero d] (X : Model P d) {D : P → ℝ}

theorem exists_wide (cv : IsConvex D) (p : 0 < ε) : ∃ R, IsConvex R ∧ X.vol (D + R) + 2 < (1 + ε) * (X.vol R - 1) := by
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨t, lt, pos⟩ := ((((top.const_div_atTop (X.vol (X.first + D))).add (((tendsto_pow_atTop (NeZero.ne d)).comp top).const_div_atTop (3 + ε))).eventually_lt_const
    (u := ε * X.vol X.first) (by simpa using mul_pos p X.vol_first)).and (eventually_gt_atTop 0)).exists
  have le := X.vol_add_smul_le X.isConvex_first cv (t := (t : ℚ)⁻¹) (by positivity) t.cast_inv_le_one
  push_cast at le
  refine ⟨(t : ℝ) • X.first, Divisors.smul_mem t.cast_nonneg X.isConvex_first, ?_⟩
  grw [show D + (t : ℝ) • X.first = (t : ℝ) • (X.first + (t : ℝ)⁻¹ • D) by match_scalars <;> field_simp,
    X.vol_smul (Divisors.add_mem X.isConvex_first (Divisors.smul_mem (by positivity) cv)) t.cast_nonneg, X.vol_smul X.isConvex_first t.cast_nonneg, le, inv_mul_eq_div]
  rw [← lt_sub_iff_add_lt', Function.comp, div_lt_iff₀ (by positivity)] at lt
  linarith

theorem eventually_wide (cv : IsConvex D) (p : 0 < ε) : ∀ᶠ V in X.systems D, ∃ (A : Set X.F) (n : ℕ), A.Finite ∧ 0 < n ∧ Close X.k ε n A ∅ ∧ 1 - ε ≤ excess X.k n A ∅ ∧
    Close X.k ε (n * ε) (tens V A) (od '' A) := by
  obtain ⟨⟨θ, θ0, small⟩, Q, q⟩ := And.intro (exists_between (lt_min (by positivity : 0 < ε / 4) one_pos)) (X.exists_near cv)
  rw [lt_min_iff] at small
  replace q := q.sup .zero
  obtain ⟨R, cR, wide⟩ := exists_wide X q.1 θ0
  obtain ⟨T, t⟩ := X.exists_near cR
  have v0 := Free.vol_nonneg X (q.add t).1
  have w0 : 0 < X.vol R - 1 := pos_of_mul_pos_right (wide.trans' (by positivity)) (by positivity)
  obtain ⟨m, low, high⟩ : ∃ m : ℕ, X.vol (D ⊔ 0 + R) + 1 ≤ m ∧ m ≤ (1 + θ) * (X.vol R - 1) := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  refine systems_mono (le_sup_left (b := 0)) (((systems_defect q t (by linarith) θ0)).mono fun V h => ?_)
  obtain ⟨i, h, few, rich⟩ := (h.and (((q.add t).eventually_few_tailChartSectionSet θ0).and (t.eventually_le_excess_tailChartSectionSet w0 (sub_one_lt _) θ0))).exists
  have κ0 := tailChartUnit_pos (X := X) i
  have fin (Q) : (X.tailChartSectionSet Q i).Finite := Pads.finite_pad ..
  have sub : X.tailChartSectionSet T i ⊆ X.tailChartSectionSet (Q ⊔ 0 + T) i := Pads.pad_mono _ fun G => le_add_of_nonneg_left (le_max_right (Q i.1 G) 0)
  replace few := few.weaken (r' := X.tailChartUnit i * m) le_rfl (by gcongr; linarith)
  have one : (1 : ℝ) ≤ m := by linarith
  refine ⟨_, (X.chart i.1).κ i.2 * m, fin T, Nat.mul_pos (Nat.cast_pos.1 κ0) (mod_cast one), ?_⟩
  rw [Nat.cast_mul]
  refine ⟨by simpa [HasFewFunctions, Close] using (few.of (.of_subset sub)).weaken (δ := ε) (by linarith) le_rfl, le_excess fun y r z l => ?_, ?_⟩
  · have := rich.trans (excess_le (r := r * (1 + θ)) (by positivity) (l.trans (ENNReal.ofReal_le_ofReal (by grw [high]; linarith))))
    obtain o | o := le_total r 1 <;> nlinarith [norm_nonneg y]
  obtain ⟨pos, y, ny, rank⟩ := few
  obtain ⟨r, r0, e⟩ := exists_real (K := X.k) (fin (Q ⊔ 0 + T)) (span _ (X.tailChartSectionSet T i) ⊔ ideal X.k y)
  have le := le_Rk_mul_image_of_excess (mul_pos κ0 w0) rich 1 y
  simp only [one_mul, image_id', norm_one] at le
  rw [← sup_eq_right.2 (Submodule.span_mono (R := X.kᵐᵒᵖ) sub), Rk.sup_left, e] at rank
  replace le := (ENNReal.ofReal_le_ofReal_iff pos).1 (ENNReal.ofReal_add_le.trans ((add_le_add le le_rfl).trans rank))
  obtain ⟨g, same⟩ := exists_move_on TestsBoundedBy.odd (fin (Q ⊔ 0 + T)).countable
  have close := Close.copy (K := X.k) (δ := θ) g ⟨r0, y, ny, e.le⟩
  rw [← image_congr same, ← image_congr (same · <| sub ·)] at close
  refine ((Close.of_excess κ0.le h).trans close).weaken (by linarith) ?_
  have : X.vol R - 1 ≤ m := by linarith [Free.vol_mono X cR (q.add t).1 (le_add_of_nonneg_left le_sup_right)]
  have := mul_le_mul_of_nonneg_left (show θ + m - (X.vol R - 1) * (1 - ‖y‖ - θ) ≤ m * ε by nlinarith) κ0.le
  linarith

end FormsAsCovers.Summit.Far.Halves.Large
