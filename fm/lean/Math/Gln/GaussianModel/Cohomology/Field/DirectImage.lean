import Gln.GaussianModel.Cohomology.Field.Defs
noncomputable section
namespace GaussianCohomology
open Filter Topology Function GaussianFoundations.Laurent MeasureTheory
variable {k R L B Δ : Type} [CommRing k] [OpField R] [OpField L] [Algebra k R] [Algebra k L] [Ring B] [Algebra k B]
  [Group Δ] [TopologicalSpace Δ] (ρ : OpAction Δ L)

def IsMixture (σ m : B → L) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → L) (d : ι → Δ),
  CompleteOrthogonalIdempotents e ∧ (∀ i b, e i ⫫ σ b) ∧ ∀ b, m b = ∑ i, e i * ρ (d i) (σ b)

variable {ρ} in
theorem IsMixture.exists_algHom (fix : ∀ d c, ρ d (algebraMap k L c) = algebraMap k L c) {σ : B →ₐ[k] L} {m} (h : IsMixture ρ σ m) :
    ∃ τ : B →ₐ[k] L, ⇑τ = m := by
  classical
  obtain ⟨ι, _, e, d, o, a, h⟩ := h
  refine ⟨⟨.mk' ⟨⟨m, by simp [h, o.complete]⟩, fun x y => ?_⟩ (by simp [h, mul_add, Finset.sum_add_distrib]),
    fun _ => (h _).trans (by simp [fix, ← Finset.sum_mul, o.complete])⟩, rfl⟩
  have (i j : ι) := ((ρ (d i)).apart (a j x).symm).commute.mul_mul_mul_comm
  simp [h, Finset.sum_mul_sum, this, o.mul_eq]

namespace Fields
variable [IsTopologicalGroup Δ] [CompactSpace Δ]

theorem exists_metrisable {ι : Type} [Fintype ι] (x : ι → L) : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : CGroup G)
    (f : Δ →ₜ* G), Surjective f ∧ ∀ d, f d = 1 → ∀ i, ρ d (x i) = x i := by
  let _ : MulAction Δ L := { smul d := ρ d, one_smul := ρ.one_apply, mul_smul := ρ.mul_apply }
  have c : Continuous fun d : Δ => d • x := continuous_pi fun _ => ρ.continuous _
  let N := (MulAction.stabilizer Δ x).normalCore
  let F := ContinuousMap.curry ⟨fun p : Δ × Δ => (p.1 * p.2) • x, c.comp continuous_mul⟩
  have eq (d e : Δ) : F d = F e ↔ d⁻¹ * e ∈ N := ContinuousMap.ext_iff.trans <| inv_surjective.forall.trans <| forall_congr' fun a =>
    eq_comm.trans <| (inv_smul_eq_iff (g := d * a⁻¹) (a := (e * a⁻¹) • x)).symm.trans (by simp [smul_smul, mul_assoc])
  have emb : IsClosedEmbedding (X := Δ ⧸ N) (Quotient.lift F fun _ _ h => (eq ..).2 (QuotientGroup.leftRel_apply.1 h)) :=
    Continuous.isClosedEmbedding (F.continuous.quotient_lift _) (by rintro ⟨d⟩ ⟨e⟩ h; exact QuotientGroup.eq.2 ((eq d e).1 h))
  have := emb.t2Space; have := emb.isEmbedding.metrizableSpace
  let _ := borel (Δ ⧸ N)
  exact ⟨Δ ⧸ N, _, _, ‹_›, { borel := ⟨rfl⟩ }, quotHom N, QuotientGroup.mk_surjective,
    fun d h => congrFun (Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff d).1 h) : d • x = x)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (u : Label L G)

def riemann {α : Type} (p : SimpleFunc G α) (x : α → L) : L := ∑ d ∈ p.range, u (p ⁻¹' {d}) * x d

section
omit [Group G] [TopologicalSpace G] [CGroup G]
variable {α β : Type} (p : SimpleFunc G α)

theorem riemann_map (f : α → β) (x : β → L) : riemann u (p.map f) x = riemann u p (x ∘ f) := by
  classical
  rw [riemann, SimpleFunc.range_map]
  refine Finset.sum_image' _ fun a _ => ?_
  rw [SimpleFunc.map_preimage_singleton, ← Finset.set_biUnion_preimage_singleton,
    ← u.sum (fun _ _ => p.measurableSet_fiber _) (Set.pairwiseDisjoint_fiber ..), Finset.sum_mul]
  exact Finset.sum_congr rfl (by simp +contextual)

theorem parts : CompleteOrthogonalIdempotents fun d : p.range => u (p ⁻¹' {d.1}) := by
  refine ⟨⟨fun _ => u.idem _, fun d e n => ?_⟩, ?_⟩
  · exact (u.mul (p.measurableSet_fiber _) (p.measurableSet_fiber _)).trans (by rw [(Disjoint.preimage _ (by simpa)).inter_eq, u.empty])
  · rw [Finset.sum_coe_sort _ fun d => u (p ⁻¹' {d}), u.sum (fun _ _ => p.measurableSet_fiber _) (Set.pairwiseDisjoint_fiber ..),
      Finset.set_biUnion_preimage_singleton]; simp

theorem riemann_sub_le (q : SimpleFunc G α) {x : α → L} (a : ∀ d, x d ⫫ u) {ε : ℝ} (h : ∀ t, ‖x (p t) - x (q t)‖ ≤ ε) :
    ‖riemann u p x - riemann u q x‖ ≤ ε := by
  rw [show riemann u p x = _ from riemann_map u (p.pair q) (·.1) x, show riemann u q x = _ from riemann_map u (p.pair q) (·.2) x,
    riemann, riemann, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun d => u.law.real (p.pair q ⁻¹' {d}) * ε) (SimpleFunc.forall_mem_range.2 fun t => ?_)).trans ?_
  · rw [← mul_sub, comp_apply, comp_apply, Apart.rank_mul (Label.apply_apart ((a _).sub (a _)).symm), u.rank (SimpleFunc.measurableSet_fiber ..)]; gcongr; exact h t
  · rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _ fun _ _ => SimpleFunc.measurableSet_fiber ..]; simp
end

theorem exists_fine {f : Δ →ₜ* G} (s : Surjective f) {N} (h : N ∈ 𝓝 (1 : G)) : ∃ p : SimpleFunc G Δ, ∀ t, t * f (p t) ∈ N := by
  classical
  suffices ∃ p : SimpleFunc G Δ, ∀ t ∈ Set.univ, t * f (p t) ∈ interior N from this.imp fun _ h t => interior_subset (h t trivial)
  refine isCompact_univ.induction_on (p := fun A => ∃ p : SimpleFunc G Δ, ∀ t ∈ A, t * f (p t) ∈ interior N) ⟨1, nofun⟩
    (fun _ _ l => .imp fun _ h t m => h t (l m)) (fun _ _ ⟨p, a⟩ ⟨q, b⟩ => ?_) fun t _ => ?_
  · have o : MeasurableSet {t | t * f (p t) ∈ interior N} := (measurable_id.mul (p.map f).measurable) measurableSet_interior
    refine ⟨p.piecewise _ o q, fun t m => ?_⟩
    rw [SimpleFunc.piecewise_apply]; split; exacts [‹_›, b t (m.resolve_left (mt (a t) ‹_›))]
  · obtain ⟨d, e⟩ := s t⁻¹
    exact ⟨_, nhdsWithin_le_nhds ((isOpen_interior.preimage (continuous_mul_const (f d))).mem_nhds (by simpa [e, mem_interior_iff_mem_nhds])),
      .const _ d, fun _ => id⟩

theorem exists_riemann {f : Δ →ₜ* G} (s : Surjective f) (moves : ∀ d, u.image (ρ d) = u.map (· * f d)) : ∃ p : ℕ → SimpleFunc G Δ,
    ∀ x, x ⫫ u → (∀ d, f d = 1 → ρ d x = x) → ∃ y, (∀ d, ρ d y = y) ∧ Tendsto (fun n => riemann u (p n) (ρ · x)) atTop (𝓝 y) := by
  obtain ⟨N, basis⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose p fine using fun n => exists_fine s (basis.mem n)
  refine ⟨p, fun x a fix => ?_⟩
  have near {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ q : SimpleFunc G Δ, (∀ t, t * f (q t) ∈ N n) → dist (riemann u q (ρ · x)) (riemann u (p n) (ρ · x)) < ε := by
    have := f.continuous.isClosedMap.eventually_nhds_fiber (p := fun d => dist (ρ d x) x ≤ ε / 2) 1 fun d h =>
      ((ρ.continuous x).tendsto' d x (fix d h)).eventually_mem (Metric.closedBall_mem_nhds x (half_pos pos))
    replace := ((show Continuous fun t : G × G => t.1⁻¹ * t.2 by fun_prop).tendsto' (1, 1) 1 (by simp)).eventually this
    rw [nhds_prod_eq] at this
    obtain ⟨V, v, h⟩ := eventually_prod_self_iff'.1 this
    filter_upwards [basis.eventually_subset v] with n l q m
    refine (dist_eq_norm ..).trans_lt ((riemann_sub_le u _ _ (fun d => (ρ d).apart a) fun t => ?_).trans_lt (half_lt_self pos))
    simpa [← (ρ (p n t)).isometry.dist_eq _ x, dist_eq_norm (ρ _ _) (ρ _ _), ρ.mul_apply] using
      h _ (l (fine n t)) _ (l (m t)) ((p n t)⁻¹ * q t) (by simp [mul_assoc])
  obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => riemann u (p n) (ρ · x)) <| Metric.cauchySeq_iff'.2 fun ε pos =>
    (near pos).exists.imp fun n h m l => h _ fun t => basis.antitone l (fine m t)
  refine ⟨y, fun d => eq_of_forall_dist_le fun ε pos => le_of_tendsto ((((ρ d).continuous.tendsto y).comp t).dist t) ((near pos).mono fun n h => ?_), t⟩
  convert (h (((p n).comp _ (measurable_mul_const (f d))).map (d * ·)) fun t => by simpa [mul_assoc] using fine n (t * f d)).le using 2
  rw [riemann_map, comp_apply, riemann, map_sum]
  refine Finset.sum_congr (Finset.coe_injective (by simp [(mul_right_surjective (f d)).range_comp])) fun e _ => ?_
  rw [map_mul, ← Label.image_apply, moves, u.map_apply ((p n).measurableSet_fiber e), ← ρ.mul_apply]; rfl

end Fields

theorem exists_directImage [IsTopologicalGroup Δ] [CompactSpace Δ] [fg : Algebra.FiniteType k B] {ρ : OpAction Δ L} {φ : R →ₒ[k] L}
    (gal : ρ.Over φ.toOpHom) (faithful : ρ.Faithful) (σ : B →ₐ[k] L) :
    ∃ (τ : B →ₐ[k] R) (m : ℕ → B →ₐ[k] L), (∀ n, IsMixture ρ σ (m n)) ∧ ∀ b, Tendsto (m · b) atTop (𝓝 (φ (τ b))) := by
  have scalar (d c) : ρ d (algebraMap k L c) = algebraMap k L c := φ.commutes' c ▸ gal.fixes d _
  obtain ⟨s, gen⟩ := fg
  obtain ⟨G, _, _, _, _, f, onto, fix⟩ := Fields.exists_metrisable ρ fun b : s => σ b
  obtain ⟨u, moves⟩ := gal.exists_label faithful f
  obtain ⟨a, fresh⟩ := Frame.exists_fresh fun b : s => σ b
  have good (b) : σ b ⫫ u a ∧ ∀ d, f d = 1 → ρ d (σ b) = σ b := by
    induction (gen.ge trivial : b ∈ _) using Algebra.adjoin_induction with
    | mem b m => exact ⟨(fresh.hom u).symm.apply ⟨b, m⟩, fun d h => fix d h ⟨b, m⟩⟩
    | algebraMap c => exact ⟨.of_fixed (by simp), by simp [scalar]⟩
    | add _ _ _ _ x y => exact ⟨map_add σ .. ▸ x.1.add y.1, by simp +contextual [x.2, y.2]⟩
    | mul _ _ _ _ x y => exact ⟨map_mul σ .. ▸ x.1.mul y.1, by simp +contextual [x.2, y.2]⟩
  obtain ⟨p, h⟩ := Fields.exists_riemann ρ (u a) onto (moves · a)
  have mix (n) : IsMixture ρ σ fun b => Fields.riemann (u a) (p n) (ρ · (σ b)) :=
    ⟨(p n).range, inferInstance, _, Subtype.val, Fields.parts (u a) (p n), fun _ b => Label.apply_apart (good b).1.symm, 
      fun b => (Finset.sum_coe_sort _ fun d => u a (p n ⁻¹' {d}) * ρ d (σ b)).symm⟩
  choose m e using fun n => (mix n).exists_algHom scalar
  have (b : B) : ∃ y, Tendsto (m · b) atTop (𝓝 (φ y)) := by
    obtain ⟨y, i, t⟩ := h _ (good b).1 (good b).2
    obtain ⟨y, rfl⟩ := gal.mem_range.2 i
    exact ⟨y, by simpa [e] using t⟩
  choose τ t using this
  have eq {b y} (h : Tendsto (m · b) atTop (𝓝 (φ y))) := φ.injective (tendsto_nhds_unique (t b) h)
  exact ⟨⟨.mk' ⟨⟨τ, eq (by simp)⟩, fun x y => eq (by simpa using (t x).mul (t y))⟩ fun x y => eq (by simpa using (t x).add (t y)), 
    fun _ => eq (by simp [AlgHomClass.commutes φ])⟩,
    m, fun n => e n ▸ mix n, t⟩

end GaussianCohomology
