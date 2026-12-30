import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BezoutGenerator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset MulOpposite

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {n : ℕ} {ε : ℝ} {t : Finset ι} {z : ι → F}

theorem exists_cut (n0 : 0 < n) (small : ∀ i ∈ t, size K n (z i) < ε) : ∃ c : K, ‖1 - c‖ ≤ #t * ε ∧ ∀ i ∈ t, ‖cut K F n * z i * emb K F c‖ ≤ ε / n := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert i t o k =>
    simp only [forall_mem_insert] at small ⊢
    obtain ⟨c, l, k⟩ := k small.2
    have p : (0 : ℝ) < n := mod_cast n0
    obtain ⟨δ, lt, gt⟩ := exists_between ((lt_div_iff₀' p).2 ((size_mul_le _ c).trans_lt small.1))
    obtain ⟨q, y, le, dim⟩ := Diagonal.Seeds.HasFewFunctions.of_excess p.le lt
    obtain ⟨a, lt, w, e⟩ := exists_of_Rk_lt (dim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg q).2 ((lt_div_iff₀' p).1 gt)))
    refine ⟨c * (1 - a), ?_, ?_, fun j m => by grw [map_mul, ← mul_assoc, rank_mul_le_left, k j m]⟩
    · grw [show 1 - c * (1 - a) = 1 - c + c * a by noncomm_ring, norm_add_le, rank_mul_le_right, l, lt]; simp [o, add_mul]
    · grw [show cut K F n * z i * emb K F (c * (1 - a)) = y * w by rw [← e]; simp [mul_sub, mul_assoc], rank_mul_le_left, le, gt]

theorem exists_sample [Serves K F] [Algebra ℚ F] (n0 : 0 < n) (p : 0 < ε) (small : ∀ i ∈ t, size K n (z i) < ε) (u : F) : ∃ a c : Fin n → K,
    (∀ i ∈ t, ‖∑ j, od (emb K F (a j)) * z i * emb K F (c j)‖ ≤ ε) ∧ size K n u ≤ ‖∑ j, od (emb K F (a j)) * u * emb K F (c j)‖ + (#t + 1) * ε := by
  obtain ⟨c, large, small⟩ := exists_cut n0 small
  obtain ⟨a, b, e⟩ := exists_compression (x := corner K n) (n := n) (by simp [corner_spec.2, n0.ne'])
  let w := cut K F n * (u * emb K F c)
  let α j := od (emb K F (a j))
  obtain ⟨x, m, h⟩ := Tiles.exists_column (.span Kᵐᵒᵖ (.range (α · * w))) ⊥ 1 p (δ := ε / n) (by positivity)
  obtain ⟨f, sum⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  have eq (z j) : od (emb K F (a j * corner K n)) * z * emb K F (c * (f j).unop) = α j * (cut K F n * z * emb K F c) * emb K F (f j).unop := by simp only [map_mul, mul_assoc, α]
  refine ⟨(a · * corner K n), fun j => c * (f j).unop, fun i m => (norm_sum_le_of_le _ (n := fun _ => ε / n) fun j _ => ?_).trans_eq (by simp; field), ?_⟩
  · grw [eq, rank_mul_le_left, rank_mul_le_right, small i m]
  have cut_eq : ‖cut K F n‖ = (n : ℝ)⁻¹ := by simp [corner_spec.2]
  have le : ‖w‖ ≤ (n : ℝ)⁻¹ := cut_eq ▸ rank_mul_le_left ..
  suffices n * ‖w‖ ≤ ‖x‖ + ε by
    have l := size_add_le (K := K) (n := n) (u * emb K F c) (u * emb K F (1 - c))
    grw [← mul_add, ← map_add, add_sub_cancel, map_one, mul_one, size_mul_le_norm u (1 - c), size_le_norm (u * _)] at l
    rw [show ∑ j, od (emb K F (a j * corner K n)) * u * emb K F (c * (f j).unop) = x from .trans (sum_congr rfl fun j _ => by rw [eq, mul_assoc _ u]; rfl) sum]
    linarith
  have one : n * (n : ℝ)⁻¹ = 1 := by field
  obtain h | h := h
  · have : 1 - ε ≤ ‖x‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (by simpa using h)
    nlinarith [n.cast_nonneg (α := ℝ)]
  simp only [map_one, mul_one, sup_bot_eq] at h
  have top : (⊤ : RIdeal F) ≤ ⨆ j, img (α j * cut K F n) := fun s _ => by
    rw [← show ∑ j, α j * cut K F n * (od (emb K F (b j)) * s) = s by simpa [α, sum_mul, mul_assoc] using congr(od (emb K F $e) * s)]
    exact Submodule.sum_mem_iSup fun j => Tiles.img_le_of_dvd (dvd_mul_right ..) (Submodule.mem_span_singleton_self _)
  have each j : Rk (img (α j * cut K F n)) (img x) ≤ .ofReal ((n : ℝ)⁻¹ - ‖w‖ + ε / n) := by
    grw [Rk.triangle _ (img (α j * w)), h _ (Submodule.subset_span ⟨j, rfl⟩), Tiles.img_mul' (α j), Tiles.img_mul' (α j), Rk.map_le,
      ENNReal.ofReal_add (sub_nonneg.2 le) (by positivity), ENNReal.ofReal_sub _ (norm_nonneg _), ← cut_eq]
    refine add_le_add (ENNReal.le_sub_of_add_le_right (by simp) ?_) le_rfl
    have := Rk.sup_left (img w) (img (cut K F n)) ⊥
    rw [sup_eq_right.2 (Tiles.img_le_of_dvd (dvd_mul_right ..)), add_comm] at this
    simpa using this.ge
  have l : Rk (img (1 : F)) ⊥ ≤ ∑ _j : Fin n, .ofReal ((n : ℝ)⁻¹ - ‖w‖ + ε / n) + Rk (img x) ⊥ :=
    (Rk.triangle ..).trans (add_le_add ((Rk.mono_left (le_top.trans top)).trans ((Rk.iSup_le_sum ..).trans (sum_le_sum fun j _ => each j))) le_rfl)
  have := sub_nonneg.2 le
  have k : 1 ≤ n * ((n : ℝ)⁻¹ - ‖w‖ + ε / n) + ‖x‖ := by
    rw [← ENNReal.one_le_ofReal, ENNReal.ofReal_add (by positivity) (norm_nonneg _), ENNReal.ofReal_mul n.cast_nonneg]; simpa using l
  linarith [show n * (ε / n) = ε by field]

end FormsAsCovers.Summit.Far.Wild.Base
