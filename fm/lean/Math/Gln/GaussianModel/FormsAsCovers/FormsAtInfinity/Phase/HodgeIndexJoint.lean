import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.HodgeIndexPolytopes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.HodgeRiemannSign
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology

section
variable {d : ℕ} {P : Type} [Meets d P] {H K a b : P → ℝ} {x : Graph.Cycle P}

variable (P) in
def Hodge : Prop := ∀ ⦃x : Graph.Cycle P⦄ ⦃H K : P → ℝ⦄, Nef x → IsConvex H → IsConvex K →
  deg (cl H * (cl H * x)) * deg (cl K * (cl K * x)) ≤ deg (cl H * (cl K * x)) ^ 2

theorem exists_polys (h : IsConvex H) : ∃ T : ℝ → P → ℝ, (∀ᶠ ε in 𝓝[>] 0, Graph.IsPoly (T ε)) ∧ ∀ {x : Graph.Cycle P}, Nef x →
    (∀ {K}, IsConvex K → Tendsto (fun ε => deg (cl (T ε) * (cl K * x))) (𝓝[>] 0) (𝓝 (deg (cl H * (cl K * x))))) ∧
      Tendsto (fun ε => deg (cl (T ε) * (cl (T ε) * x))) (𝓝[>] 0) (𝓝 (deg (cl H * (cl H * x)))) := by
  choose! T poly near using Meets.dense h
  refine ⟨T, eventually_nhdsWithin_of_forall poly, fun {x} n => ?_⟩
  obtain ⟨C, -, le⟩ := exists_bound_two n
  have key {K : ℝ → P → ℝ} {M} (z : 0 < M) (k : ∀ ε ∈ Set.Ioo 0 1, IsConvex (K ε) ∧ ∀ p, |K ε p| ≤ M * weak p) :
      Tendsto (fun ε => deg (cl H * (cl (K ε) * x)) - deg (cl (T ε) * (cl (K ε) * x))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := (C * M * ·)) ?_ ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε m
    simpa [cl_sub, sub_mul] using le m.1 z (h.isDivisor.sub (poly ε m.1).convex.isDivisor) (k ε m).1 (near ε m.1) (k ε m).2
  have one {K} (k : IsConvex K) : Tendsto (fun ε => deg (cl (T ε) * (cl K * x))) (𝓝[>] 0) (𝓝 (deg (cl H * (cl K * x)))) := by
    obtain ⟨M, z, l⟩ := k.isDivisor.le_weak
    simpa using (key z fun _ _ => ⟨k, l⟩).const_sub (deg (cl H * (cl K * x)))
  obtain ⟨M, z, l⟩ := h.isDivisor.le_weak
  refine ⟨one, ?_⟩
  simpa [mul_left_comm (cl H) (cl (T _))] using (one h).sub (key (K := T) (add_pos z one_pos) fun ε m => ⟨(poly ε m.1).convex, fun p => by
    nlinarith [near ε m.1 p, l p, abs_sub_abs_le_abs_sub (T ε p) (H p), abs_sub_comm (T ε p) (H p), m.2, weak_pos p]⟩)

theorem hodge_of_poly (h : ∀ ⦃x : Graph.Cycle P⦄ ⦃H K : P → ℝ⦄, Made Graph.IsPoly x → Graph.IsPoly H → Graph.IsPoly K →
    deg (cl H * (cl H * x)) * deg (cl K * (cl K * x)) ≤ deg (cl H * (cl K * x)) ^ 2) : Hodge P := by
  intro x H K n
  have step {H K} (a : IsConvex H) (b : IsConvex K) (l : ∀ H, Graph.IsPoly H → deg (cl H * (cl H * x)) * deg (cl K * (cl K * x)) ≤ deg (cl H * (cl K * x)) ^ 2) :
      deg (cl K * (cl K * x)) * deg (cl H * (cl H * x)) ≤ deg (cl K * (cl H * x)) ^ 2 := by
    obtain ⟨T, p, t⟩ := exists_polys a
    rw [mul_comm, mul_left_comm (cl K) (cl H)]
    exact le_of_tendsto_of_tendsto ((t n).2.mul_const _) (((t n).1 b).pow 2) (p.mono fun _ => l _)
  refine fun a b => step b a fun K k => step a k.convex fun H p => ?_
  suffices ∀ y, Made Graph.IsPoly y → deg (cl H * (cl H * (x * y))) * deg (cl K * (cl K * (x * y))) ≤ deg (cl H * (cl K * (x * y))) ^ 2 by simpa using this 1 .one
  clear step
  induction n with
  | one => exact fun y m => by simpa using h m p k
  | @cons F x c n ih =>
    intro y m
    obtain ⟨T, q, t⟩ := exists_polys c
    have lim {A B : P → ℝ} (a : Graph.IsPoly A) (b : Graph.IsPoly B) :
        Tendsto (fun ε => deg (cl A * (cl B * (x * (cl (T ε) * y))))) (𝓝[>] 0) (𝓝 (deg (cl A * (cl B * (cl F * x * y))))) := by
      convert (t ((n.mul m.nef).cons b.convex)).1 a.convex using 3 <;> ring_nf
    exact le_of_tendsto_of_tendsto ((lim p p).mul (lim k k)) ((lim p k).pow 2) (q.mono fun _ q => ih _ (m.cons q))

end

open GaussianFoundations in
theorem hodge_joined {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [Subsingleton (NumberField.InfinitePlace (Fld n))] {J : Joined L n}
    {P : Type} [PairPlaces n P] {S} (r : Realises P J.numbers S) : Hodge P := by
  have lift {H : P → ℝ} : Graph.IsPoly H → ∃ Δ, IsPolytope Δ ∧ (fun p : P => Δ (pair p).val) = H := fun ⟨s, ne, u, e⟩ => by
    choose! φ k using fun v m => PairPlaces.exists_exponent (u v m)
    exact ⟨_, .fun_finsetSup' ne fun v _ => isPolytope_unit (φ v), funext fun p => ((e p).trans (Finset.sup'_congr ne rfl (k · · p))).symm⟩
  refine hodge_of_poly fun x H K m h' k' => ?_
  obtain ⟨j, ω, p, rfl⟩ : ∃ (j : ℕ) (ω : Fin j → _), (∀ i, IsPolytope (ω i)) ∧ ∏ i, cl (fun p : P => ω i (pair p).val) = x := by
    induction m with
    | one => exact ⟨0, Fin.elim0, by simp⟩
    | cons a _ b =>
      obtain ⟨⟨Δ, q, rfl⟩, j, ω, p, rfl⟩ := And.intro (lift a) b
      exact ⟨_, Fin.cons Δ ω, Fin.cases q p, Fin.prod_univ_succ _⟩
  obtain ⟨⟨H, h, rfl⟩, K, k, rfl⟩ := And.intro (lift h') (lift k')
  have e {A B} (a : IsPolytope A) (b : IsPolytope B) := r.computes (D := Fin.cons A (Fin.cons B ω)) (Fin.cases a.toric (Fin.cases b.toric fun i => (p i).toric))
  by_cases dim : j + 1 + 1 = 2 * frank n
  · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at e
    rw [e h h, e k k, e h k]
    have (m) (Y : Numbers (Joint n) m) (e : j + 1 + 1 = m) (a : Sign.HasPowers Y) (b : Sign.IsSteady Y) (c : 0 < Y.num (Chow.of J.Q ^ m)) :
        Y.num (.of H * (.of H * ∏ i, .of (ω i))) * Y.num (.of K * (.of K * ∏ i, .of (ω i))) ≤ Y.num (.of H * (.of K * ∏ i, .of (ω i))) ^ 2 := by
      subst e; exact index a b J.polytope c p h k
    exact this _ _ dim J.hasPowers J.isSteady J.big
  · have := (e h h).trans (J.numbers.graded _ dim)
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
    simp [this, sq_nonneg]

end FormsAsCovers.Infinity.Phase
