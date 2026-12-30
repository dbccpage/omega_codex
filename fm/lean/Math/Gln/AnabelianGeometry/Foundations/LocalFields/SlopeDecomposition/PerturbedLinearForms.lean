import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part03
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.LinearForms
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace K V]

private theorem rec0 (z y : ℕ → V) (hy : Tendsto y atTop (nhds 0))
    (h : ∀ n, ‖z (n + 1)‖ ≤ ‖z n‖ / 2 + ‖y n‖) : Tendsto z atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hy ⊢
  simp only [dist_zero_right] at hy ⊢
  intro ε he
  obtain ⟨N, hN⟩ := hy (ε / 4) (by positivity)
  have b : ∀ k, ‖z (N + k)‖ ≤ ε / 2 + (1 / 2) ^ k * ‖z N‖ := by
    intro k
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have := h (N + k)
      have := hN (N + k) (by omega)
      rw [← add_assoc, pow_succ]; linarith
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const ‖z N‖
  rw [zero_mul] at t
  obtain ⟨M, hM⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N + M, fun n hn => ?_⟩
  have := b (n - N)
  have := hM (n - N) (by omega)
  rw [show N + (n - N) = n by omega] at *
  linarith

theorem exists_perturbed_linearForms_tendsto_iterate_iff [IsUltrametricDist K] [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖) (φ δ : V →+ V)
    (hδ : ∀ (c : K) v, δ (c • v) = si c • δ v) (hδn : ∀ v, ‖δ v‖ ≤ ‖v‖ / 2)
    {h : ℕ} (a : Fin h → V →+ K) (e : Fin h → V) (ha : ∀ u (c : K) v, a u (c • v) = si c * a u v)
    (A : ℝ) (hA : 0 ≤ A) (han : ∀ u v, ‖a u v‖ ≤ A * ‖v‖) (hφ : ∀ v, φ v = δ v + ∑ u, a u v • e u) :
    ∃ (D : ℕ) (l : Fin D → V →L[K] K) (v : Fin D → V) (G : GL (Fin D) K),
      (∀ i j, l i (v j) = if i = j then 1 else 0) ∧ (∀ i m, l i (φ m) = ∑ j, G.val i j * si (l j m)) ∧
      ∀ m, Tendsto (fun n => φ^[n] m) atTop (nhds 0) ↔ ∀ i, l i m = 0 := by
  obtain ⟨R, _, co, T⟩ := s1_holds K si hs
  have d0 : ∀ v, Tendsto (fun n => δ^[n] v) atTop (nhds 0) := fun v =>
    rec0 _ (fun _ => 0) tendsto_const_nhds fun n => by
      rw [Function.iterate_succ_apply']; simpa using hδn _
  have d1 : ∀ v n, ‖δ^[n] v‖ ≤ ‖v‖ := fun v n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hδn (δ^[n] v); have := norm_nonneg (δ^[n] v); linarith
  have ex : ∀ u v, ∃ x : R, co x 0 = 0 ∧ ∀ n, co x (n + 1) = a u (δ^[n] v) := fun u v => by
    obtain ⟨x, hx⟩ := (T.2.1 (fun n => Nat.casesOn n 0 fun n => a u (δ^[n] v))).2 (by
      refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm (fun n => han u (δ^[n] v)) ?_)
      simpa using (d0 v).norm.const_mul A)
    exact ⟨x, by rw [hx]; rfl, fun n => by rw [hx]⟩
  choose X X0 X1 using ex
  let S : Matrix (Fin h) (Fin h) R := 1 - Matrix.of fun u w => X u (e w)
  obtain ⟨N, C, H⟩ := s3_holds K si hs R co h S T (fun i j => by
    simp only [S, Matrix.sub_apply, Matrix.of_apply, map_sub, Pi.sub_apply, X0, Matrix.one_apply]
    split_ifs <;> simp [T.2.2.1])
  let t : ℕ → (Fin h × Fin N → K) →+ V := fun n => AddMonoidHom.mk'
    (fun w => ∑ u, (if hn : n < N then si^[n] (w (u, ⟨n, hn⟩)) else 0) • e u) (fun x y => by
      split_ifs <;> simp [iterate_map_add, add_smul, Finset.sum_add_distrib])
  have tdef : ∀ n w, t n w = ∑ u, (if hn : n < N then si^[n] (w (u, ⟨n, hn⟩)) else 0) • e u :=
    fun _ _ => rfl
  refine exists_linearForms_tendsto_iterate_iff hs φ (fun c v => ?_) t (fun n c w => ?_) (|C| * A) fun m => ?_
  · simp only [hφ, hδ, ha, smul_add, Finset.smul_sum, mul_smul]
  · simp only [tdef]
    split_ifs <;> simp [iterate_map_mul, Finset.smul_sum, mul_smul]
  obtain ⟨q, r, E, hr, hb⟩ := H fun u => X u m
  choose w hw using fun p : Fin h × Fin N => (si.surjective.iterate p.2.1) (co (r p.1) p.2.1)
  have tw : ∀ n, t n w = ∑ u, co (r u) n • e u := fun n => by
    rw [tdef]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hn
    · rw [← hw (u, ⟨n, hn⟩)]
    · rw [hr u n (by omega)]
  have E' : ∀ u n, co (r u) n = co (X u m) n - co (q u) n +
      ∑ w, ∑ i ∈ Finset.range (n + 1), co (X u (e w)) i * si^[i] (co (q w) (n - i)) := fun u n => by
    have : X u m = _ := congrFun E u
    rw [this]
    simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, map_add, map_sub]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, Finset.sum_apply, T.2.2.2]
    ring
  let z : ℕ → V := fun n => δ^[n] m +
    ∑ w, ∑ i ∈ Finset.range (n + 1), si^[i] (co (q w) (n - i)) • δ^[i] (e w)
  have z1 : ∀ n, z (n + 1) = δ (z n) + ∑ w, co (q w) (n + 1) • e w := fun n => by
    simp only [z, map_add, map_sum, hδ, Finset.sum_range_succ' _ (n + 1), Finset.sum_add_distrib,
      Function.iterate_succ_apply', Nat.add_sub_add_right, ← add_assoc]
    rfl
  refine ⟨w, z, ?_, rec0 z (fun n => ∑ w, co (q w) (n + 1) • e w) ?_ fun n => ?_, ?_, fun n => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    rw [← norm_iterate_eq hs p.2.1, hw, mul_assoc]
    refine (hb (A * ‖m‖) (fun i n => ?_) _ _).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    cases n with
    | zero => rw [X0, norm_zero]; positivity
    | succ n => rw [X1]; exact (han _ _).trans (mul_le_mul_of_nonneg_left (d1 _ _) hA)
  · have := tendsto_finsetSum Finset.univ fun w _ =>
      ((tendsto_add_atTop_iff_nat 1).2 (Nul_coeff_of_isSkewTateAlgebra T (q w))).smul_const (e w)
    simpa using this
  · rw [z1]; exact (norm_add_le _ _).trans (add_le_add (hδn _) le_rfl)
  · simp [z, tw, E', X0]
  · rw [z1, hφ, tw, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sub_smul, E']
    congr 1
    simp only [z, map_add, map_sum, ha, Finset.sum_range_succ' _ (n + 1), X0, X1, zero_mul, add_zero,
      Function.iterate_succ_apply', Nat.add_sub_add_right, mul_comm (a u _)]
    ring

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
