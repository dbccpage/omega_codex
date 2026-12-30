import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.ScalarModuloMaximalIdeal

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.A (PadicRingFiltration r1N r1_geo coeffBoundedMatrices r1_w r1_lim r1_inv r1_cm r1_cl r1_p)
variable {p : ℕ} [Fact p.Prime] {V ι : Type} [Group V] [TopologicalSpace V] {z : ι → V}
omit [Fact p.Prime] in
theorem r1_ext (fr : IsFreeProPOn₄ p z) (N : ℕ → Subgroup (FreeGroup ι)) [∀ n, (N n).Normal] (ha : Antitone N) (hf : ∀ n, Finite (FreeGroup ι ⧸ N n) ∧ IsPGroup p (FreeGroup ι ⧸ N n))
    {R : Type} [MetricSpace R] [CompleteSpace R] (c : FreeGroup ι → R) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0)) (hc : ∀ n f g, f⁻¹ * g ∈ N n → dist (c f) (c g) ≤ δ n) :
    ∃ L : V → R, Continuous L ∧ ∀ f, L (FreeGroup.lift z f) = c f := by
  have hu := fun n => haveI := (hf n).1; fr _ (hf n).2 (QuotientGroup.mk' (N n) ∘ FreeGroup.of)
  choose t ht using fun n => (hu n).exists
  have h1 : ∀ n f, t n (FreeGroup.lift z f) = QuotientGroup.mk f := fun n => DFunLike.congr_fun
    (FreeGroup.ext_hom ((t n).comp (FreeGroup.lift z)) (QuotientGroup.mk' (N n)) fun i => by simpa using congrFun (ht n).2 i)
  have h2 : ∀ m n, m ≤ n → ∀ a f, t n a = QuotientGroup.mk f → t m a = QuotientGroup.mk f := by
    intro m n hmn a f haf
    let j : FreeGroup ι ⧸ N n →* FreeGroup ι ⧸ N m := QuotientGroup.map _ _ (MonoidHom.id _) (ha hmn)
    rw [(hu m).unique (y₂ := j.comp (t n)) (ht m) ⟨(ht n).1.comp j, funext fun i => (congrArg j (congrFun (ht n).2 i)).trans rfl⟩, MonoidHom.comp_apply, haf]; rfl
  have h3 : ∀ a, ∃ L, ∀ n f, t n a = QuotientGroup.mk f → dist L (c f) ≤ δ n := by
    intro a
    choose s hs' using fun n => QuotientGroup.mk_surjective (t n a)
    have k : ∀ n m f, n ≤ m → t n a = QuotientGroup.mk f → dist (c (s m)) (c f) ≤ δ n := fun n m f hnm e =>
      hc n _ _ (QuotientGroup.eq.1 ((h2 n m hnm a _ (hs' m).symm).symm.trans e))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => c (s n)) δ
      (fun n m hnm => by rw [dist_comm]; exact k n m _ hnm (hs' n).symm) hδ)
    refine ⟨L, fun n f e => le_of_tendsto (hL.dist tendsto_const_nhds) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n] with m hm using k n m f hm e
  choose L hL using h3
  refine ⟨L, ?_, fun f => ?_⟩
  · refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨f, e⟩ := QuotientGroup.mk_surjective (t n a)
    filter_upwards [(ht n).1.eventually_eq a] with b hb
    have := hL a n f e.symm
    have := hL b n f (hb.trans e.symm)
    have := dist_triangle_right (L b) (L a) (c f)
    linarith
  · exact dist_le_zero.1 (ge_of_tendsto' hδ fun n => hL _ n f (h1 n f))
variable [Finite ι]
theorem r1_core {A : Type} [Ring A] {F : ℕ → AddSubgroup A} (h : PadicRingFiltration p F) (fr : IsFreeProPOn₄ p z) (α : ι → Aˣ) (u : ∀ i, (α i).1 - 1 ∈ F 1 ∧ (α i)⁻¹.1 ∈ F 0) : (∀ f, (FreeGroup.lift α f).1 - 1 ∈ F 1) ∧
    ∀ (l : A →+ ℂ_[p]) (δ : ℕ → ℝ), Tendsto δ atTop (nhds 0) → (∀ m, ∀ x ∈ F m, ‖l x‖ ≤ δ m) →
      ∃ L : V → ℂ_[p], Continuous L ∧ ∀ f, L (FreeGroup.lift z f) = l (FreeGroup.lift α f).1 := by
  set φ := FreeGroup.lift α
  let N := fun m => (r1N h m).comap φ
  have h0 : N 0 = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show φ _ ∈ r1N h 0
    rw [FreeGroup.lift_apply_of]; exact u i
  have b1 : ∀ f, (φ f).1 - 1 ∈ F 1 := fun f => (show f ∈ N 0 from h0 ▸ trivial).1
  have b0 : ∀ f, (φ f).1 ∈ F 0 := fun f => by simpa using add_mem (h.anti zero_le_one (b1 f)) h.one
  have m : ∀ n f, f ∈ N n ↔ (φ f).1 - 1 ∈ F (n + 1) := fun n f => ⟨And.left, fun e => ⟨e, map_inv φ f ▸ b0 _⟩⟩
  have : ∀ n, (N n).Normal := fun n => ⟨fun y s x => (m _ _).2 (by
    convert h.mul (h.mul (b0 x) s.1) (b0 x⁻¹) using 1
    · simp
    simp [mul_sub, sub_mul])⟩
  refine ⟨b1, fun l δ d e => r1_ext fr N (fun i j o f s => (m _ _).2 (h.anti (Nat.succ_le_succ o) s.1)) (PadicSimpsonCocycles.finite_isPGroup_quotient_of_filtration N h0 (fun n x s y t => (m _ _).2 ?_)
    fun n x s => (m _ _).2 ?_) _ δ d fun n x y s => ?_⟩
  · convert h.mul (h.mul (sub_mem (h.mul s.1 (b1 y)) (add_comm 1 (n + 1) ▸ h.mul (b1 y) s.1)) (b0 x⁻¹)) (b0 y⁻¹) using 1
    rw [show ((φ x).1 - 1) * ((φ y).1 - 1) - ((φ y).1 - 1) * ((φ x).1 - 1) = φ x * φ y - φ y * φ x by noncomm_ring]
    simp [sub_mul]
  · rw [map_pow, Units.val_pow_eq_pow_val, ← mul_geom_sum]
    exact h.mul s.1 (by simpa using add_mem (r1_geo h (b1 x) p).2 h.pp)
  · rw [dist_comm, dist_eq_norm, ← map_sub]
    refine e _ _ (h.anti n.le_succ ?_)
    convert h.mul (b0 x) s.1 using 1
    · simp
    simp [mul_sub]
variable {σ n : Type} [Fintype n] [DecidableEq n]
theorem r1_del (α : ι → Matrix n n (PS p σ)) (u : ∀ i k l I, ‖α i k l I‖ ≤ 1 ∧ ‖(α i - 1) k l 0‖ < 1) : ∃ δ < (1 : ℝ), ∃ dp : ‖(p : ℂ_[p])‖ ≤ δ, ∀ i, α i - 1 ∈ coeffBoundedMatrices p σ n ((norm_nonneg _).trans dp) 1 := by
  obtain ⟨x, h⟩ := Finite.exists_max fun x : Option (ι × n × n) => x.elim ‖(p : ℂ_[p])‖ fun y => ‖(α y.1 - 1) y.2.1 y.2.2 0‖
  refine ⟨_, by cases x; exacts [r1_p, (u _ _ _ 0).2], h none, fun i k l I => ?_⟩
  obtain rfl | e := eq_or_ne I 0
  · simpa using h (some (i, k, l))
  rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff I).1 e))]
  simpa using sub_mem (S := AddSubgroup _) (H := coeffBoundedMatrices p σ n zero_le_one 0) (fun k l I => by simpa using (u i k l I).1) (r1_w _ le_rfl r1_p.le).one k l I
theorem isUnit_of_norm_constCoeff_sub_one_lt {a : Matrix n n (PS p σ)} (u : ∀ k l, ‖(a - 1) k l 0‖ < 1) : IsUnit a := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero]
  simpa using B.det_sub_scalar_one_add_mul_ne_zero (a := constantCoeff.mapMatrix a) (u := -1) (x := 1) (fun k l => by
    rw [← map_one (constantCoeff (σ := σ) (R := ℂ_[p])).mapMatrix, ← map_sub, norm_neg, norm_one]; exact u k l) norm_one
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] (hP : ProP p V) (fr : IsFreeProPOn₄ p z)
include hP fr
omit [Finite ι] in
theorem denseRange_freeGroup_lift : DenseRange (FreeGroup.lift z) := mem_closed_subgroup_of_generators hP fr (FreeGroup.lift z).range.topologicalClosure (Subgroup.isClosed_topologicalClosure _)
  fun i => subset_closure ⟨.of i, FreeGroup.lift_apply_of⟩
theorem r1_main [Finite σ] (a : ι → Matrix n n (PS p σ)) (u : ∀ i k l I, ‖a i k l I‖ ≤ 1 ∧ ‖(a i - 1) k l 0‖ < 1) : ∃! ρ : V →* Matrix n n (PS p σ),
    (∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1) ∧ ρ ∘ z = a := by
  choose α e using fun i => isUnit_of_norm_constCoeff_sub_one_lt fun k l => (u i k l 0).2
  obtain rfl : (fun i => (α i).1) = a := funext e
  obtain ⟨δ, d1, dp, u1⟩ := r1_del _ u
  have d := (norm_nonneg _).trans dp
  have w := r1_w (σ := σ) (n := n) d d1.le dp
  obtain ⟨c1, c2⟩ := r1_core w fr α fun i => ⟨u1 i, r1_inv d d1 dp _ (u1 i)⟩
  choose L L1 L2 using fun k l I => c2 ⟨⟨fun x => x k l I, rfl⟩, fun _ _ => rfl⟩ _ (r1_lim d d1 I.degree) fun m x s => s k l I
  let R : V → Matrix n n (PS p σ) := fun q => of fun k l I => L k l I q
  have R2 : ∀ f, R (FreeGroup.lift z f) = (FreeGroup.lift α f).1 := fun f => Matrix.ext fun k l => funext fun I => L2 k l I f
  have dr := denseRange_freeGroup_lift hP fr
  refine existsUnique_of_exists_of_unique ⟨⟨⟨R, by simpa using R2 1⟩, dr.induction_on₂ (p := fun x y => R (x * y) = R x * R y)
    (r1_cl (fun k l I => (L1 k l I).comp continuous_mul) (r1_cm (fun k l I => (L1 k l I).comp continuous_fst) fun k l I => (L1 k l I).comp continuous_snd))
    fun f f' => by rw [← map_mul, R2, R2, R2, map_mul, Units.val_mul]⟩, fun k l I => ⟨L1 k l I, fun q => ⟨?_, lt_of_le_of_lt ?_ d1⟩⟩, funext fun i => by simpa using R2 (.of i)⟩ fun x y s t => ?_
  · refine dr.induction_on (p := fun q => ‖R q k l I‖ ≤ 1) q (isClosed_le (L1 k l I).norm continuous_const) fun f => ?_
    rw [R2]; simpa using add_mem (w.anti zero_le_one (c1 f)) w.one k l I
  · refine dr.induction_on (p := fun q => ‖(R q - 1) k l 0‖ ≤ δ) q (isClosed_le ((L1 k l 0).sub continuous_const).norm continuous_const) fun f => ?_
    rw [R2]; simpa using c1 f k l 0
  exact MonoidHom.ext (mem_closed_submonoid_of_generators₂ hP fr (x.eqLocusM y) (r1_cl (fun k l I => (s.1 k l I).1) fun k l I => (t.1 k l I).1) (congrFun (s.2.trans t.2.symm)))
omit hP fr in
theorem familiesFromGenerators_holds : familiesFromGeneratorsStatement := by
  intro p _ V _ _ _ _ _ _ _ _ _ _ z hP fr σ n _ _ _ α u
  obtain ⟨ρ, ⟨h, rfl⟩, -⟩ := r1_main hP fr α fun i k l I => ⟨(u i k l I).1, by rw [(u i k l I).2]; simp⟩
  have t : ∀ x : Matrix n n (PS p σ), constantCoeff.mapMatrix x = 1 ↔ ∀ k l, (x - 1) k l 0 = 0 := fun x => by
    rw [← map_one (constantCoeff (σ := σ) (R := ℂ_[p])).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]; rfl
  refine ⟨ρ, fun k l I => ⟨(h k l I).1, fun q => ⟨((h k l I).2 q).1, (t _).1 (mem_closed_submonoid_of_generators₂ hP fr (MonoidHom.mker (constantCoeff.mapMatrix.toMonoidHom.comp ρ)) ?_
    (fun i => (t _).2 fun k l => (u i k l 0).2) q) k l⟩⟩, rfl⟩
  exact isClosed_eq (continuous_matrix fun k l => (h k l 0).1) continuous_const
end ProPGrothendieck.SurfaceGroupOuterActions.K
