import Gln.GaussianModel.Cohomology.Complexes.Limit.RegularRepresentations
import Gln.GaussianModel.Cohomology.Window.Main
import Gln.GaussianModel.Cohomology.Field.DirectImage
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent Filter Topology
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R S : Type} [OpField R] [Algebra k R] [OpField S] [Algebra k S]

theorem Fields.continuous_mrank {m n : Type} [Fintype m] [Fintype n] : Continuous (mrank : Matrix m n R → ℝ) := by
  have le (A B : Matrix m n R) : mrank A - mrank B ≤ ∑ i, ∑ j, dist (A i j) (B i j) := by
    have := (mrank_add_le (A - B) B).trans (add_le_add_left (mrank_le_sum _) _); simpa [dist_eq_norm] using this
  exact continuous_iff_continuousAt.2 fun A => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun B => abs_sub_le_iff.2 ⟨le B A, by simpa only [dist_comm] using le A B⟩) (Continuous.tendsto' (by fun_prop) _ _ (by simp))

theorem Fields.sum_norm {ι : Type} [Fintype ι] {e : ι → R} (o : CompleteOrthogonalIdempotents e) : ∑ i, ‖e i‖ = 1 := by
  rw [← norm_one (α := R), ← o.complete]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s n h =>
    rw [Finset.sum_cons, Finset.sum_cons, h, rank_add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem n)]
    exact (Finset.sum_mul ..).trans (Finset.sum_eq_zero fun j m => o.ortho (ne_of_mem_of_not_mem m n))

namespace Window
variable {B : Type} [Ring B] [Algebra k B] {W : Window X B} {ι : Type*} {l : Filter ι} {ρ : ι → B →ₐ[k] R} {σ : B →ₐ[k] R}
  (h : ∀ i, W.Regular (ρ i) 1) (t : ∀ b, Tendsto (ρ · b) l (𝓝 (σ b)))
include h t

theorem regular_of_tendsto [l.NeBot] : W.Regular σ 1 := by
  simp only [regular_iff, Commute.one_left, implies_true, true_and, one_smul] at h ⊢
  have : Tendsto (fun i => W.test.mat.map (ρ i)) l (𝓝 (W.test.mat.map σ)) := tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun _ => t _
  exact tendsto_nhds_unique (((Fields.continuous_mrank.tendsto _).comp this).const_mul 2) (by simp [h])

theorem tendsto_cl [Infinite k] [X.IsSmooth] [Module.Finite k B] (r : W.Regular σ 1) : Tendsto (fun i => W.cl (ρ i) 1) l (𝓝 (W.cl σ 1)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨s, δ, pos, near⟩ := W.exists_near p
  filter_upwards [s.eventually_all.2 fun b _ => (tendsto_iff_norm_sub_tendsto_zero.1 (t b)).eventually_le_const pos] with i l
  exact mem_closedBall_iff_norm.2 (near R _ _ 1 1 (h i) r l (by simpa using pos.le))

end Window

namespace ClassSpace
variable [Infinite k] [X.IsSmooth]

theorem exists_window (x : ClassSpace X R) : ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (W : Window X B) (ρ : B →ₐ[k] R) (c : ℝ),
    W.Regular ρ 1 ∧ c • W.cl ρ 1 = x := by
  obtain ⟨B, _, _, _, W, ε, pos, h⟩ := Window.exists_complete X
  obtain ⟨c, p, l⟩ := exists_pos_mul_lt pos ‖x‖
  obtain ⟨ρ, r, e⟩ := h R (Window.full R) (c • x) (by simpa [norm_smul, abs_of_pos p, mul_comm] using l.le)
  exact ⟨B, _, _, ‹_›, W, ρ, c⁻¹, r, by rw [e, inv_smul_smul₀ p.ne']⟩

theorem continuous_map_alg {T : Type*} [TopologicalSpace T] {f : T → R →ₐ[k] S} (h : ∀ r, Continuous (f · r)) (x : ClassSpace X R) :
    Continuous fun t => map (f t) x := by
  obtain ⟨B, _, _, _, W, ρ, c, r, rfl⟩ := x.exists_window
  have s (t : T) : W.Regular ((f t).comp ρ) 1 := map_one (f t) ▸ (Window.regular_map (f t)).2 r
  simp only [map_smul, ← r.cl_map, map_one]
  exact (continuous_iff_continuousAt.2 fun t => Window.tendsto_cl s (fun b => (h (ρ b)).tendsto t) (s t)).const_smul c

theorem exists_rational {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ClassSpace X (AlgClosure R) →L[ℝ] E)
    (h : ∀ g x, T (map (galois k g).alg x) = T x) (x) : ∃ y, T (map (toClosure k R).alg y) = T x := by
  obtain ⟨B, _, _, _, W, ρ, c, r, rfl⟩ := x.exists_window
  obtain ⟨τ, m, mix, t⟩ := exists_directImage (φ := toClosure k R) (AlgClosure.galois R) (AlgClosure.faithful R) ρ
  have (n : ℕ) : W.Regular (m n) 1 ∧ T (W.cl (m n) 1) = T (W.cl ρ 1) := by
    obtain ⟨ι, _, e, g, o, a, q⟩ := mix n
    refine (Window.regular_mean (W := W) o (ρ := fun i => (galois k (g i)).alg.comp ρ) (fun i b => ((galois k _).apart_iff.2 (a i b).symm).symm)
      (fun i => by simpa only [map_one] using (Window.regular_map (galois k (g i)).alg).2 r) q).imp_right fun s => ?_
    have (i : ι) := r.cl_map (galois k (g i)).alg
    simp only [map_one] at this
    simp [s, this, h, ← Finset.sum_smul, Fields.sum_norm o]
  choose reg eq using this
  have s := Window.regular_of_tendsto (σ := (toClosure k R).alg.comp τ) reg t
  refine ⟨c • W.cl τ 1, ?_⟩
  simp only [map_smul, ← ((Window.regular_map (t := 1) (toClosure k R).alg).1 (by rwa [map_one])).cl_map, map_one]
  exact congrArg _ (tendsto_nhds_unique ((T.continuous.tendsto _).comp (Window.tendsto_cl reg t s)) (by simp [Function.comp_def, eq]))

end ClassSpace
end GaussianCohomology
