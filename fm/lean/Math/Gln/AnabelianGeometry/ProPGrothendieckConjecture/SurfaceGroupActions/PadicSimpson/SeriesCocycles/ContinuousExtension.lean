import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence

theorem map_surface_relator₃ {G H : Type} [Group G] [Group H] {g : ℕ} (f : G →* H) (a b : Fin g → G) :
    f (rel a b) = rel (f ∘ a) (f ∘ b) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem dense_closure_of_isProPSurfaceGroup {p h : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O]
    [TotallyDisconnectedSpace O] (x : Ix h → O) (hp : ∀ U : OpenSubgroup O, ∃ e, U.toSubgroup.index = p ^ e)
    (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : Dense (Subgroup.closure (Set.range x) : Set O) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨a, ha⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun y => a * y) ⁻¹' W) (hW.preimage (by fun_prop)) (by simpa using ha)
  obtain ⟨e, he⟩ := hp U.toOpenSubgroup
  set N : Subgroup O := U.toOpenSubgroup.toSubgroup with hN
  haveI : N.Normal := U.isNormal'
  have hcard : Nat.card (O ⧸ N) = p ^ e := he
  haveI : Finite (O ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hP : IsPGroup p (O ⧸ N) := IsPGroup.of_card hcard
  set q := QuotientGroup.mk' N with hq
  set K : Subgroup (O ⧸ N) := (Subgroup.closure (Set.range x)).map q with hK
  let y : Ix h → K := fun i => ⟨q (x i), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  have hr : rel (q ∘ x ∘ .inl) (q ∘ x ∘ .inr) = 1 := by rw [← map_surface_relator₃, hs.2.1, map_one]
  have hr' : rel (y ∘ .inl) (y ∘ .inr) = 1 := by
    apply K.subtype_injective
    rw [map_surface_relator₃, map_one]; exact hr
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := hs.2.2 K (hP.to_subgroup K) _ _ hr'
  have hql : IsLocallyConstant q := by
    haveI : DiscreteTopology (O ⧸ N) := QuotientGroup.discreteTopology U.isOpen'
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have : K.subtype.comp t = q := by
    refine (hs.2.2 _ hP _ _ hr).unique ⟨t1.comp K.subtype, ?_, ?_⟩ ⟨hql, rfl, rfl⟩
    · funext i; exact congrArg Subtype.val (congrFun t2 i)
    · funext i; exact congrArg Subtype.val (congrFun t3 i)
  have ha' : q a ∈ K := by rw [← this]; exact (t a).2
  obtain ⟨b, hb, hab⟩ := ha'
  have : a⁻¹ * b ∈ N := QuotientGroup.eq.1 hab.symm
  exact ⟨b, by simpa using hU this, hb⟩

theorem finite_isPGroup_quotient_of_filtration {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [Group.FG F] (N : ℕ → Subgroup F) [∀ n, (N n).Normal]
    (h0 : N 0 = ⊤) (hc : ∀ n, ∀ a ∈ N n, ∀ b ∈ N n, a * b * a⁻¹ * b⁻¹ ∈ N (n + 1))
    (hq : ∀ n, ∀ a ∈ N n, a ^ p ∈ N (n + 1)) (n : ℕ) : Finite (F ⧸ N n) ∧ IsPGroup p (F ⧸ N n) := by
  constructor
  · suffices (N n).FiniteIndex from inferInstance
    induction n with
    | zero => rw [h0]; infer_instance
    | succ n ih =>
      let M := (N (n + 1)).subgroupOf (N n)
      letI : CommGroup (N n ⧸ M) := { (inferInstance : Group (N n ⧸ M)) with
        mul_comm := by
          intro a b
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
          simpa [mul_assoc] using hc n _ (inv_mem b.2) _ (inv_mem a.2) }
      have : Finite (N n ⧸ M) := by
        refine CommGroup.finite_of_fg_torsion _ fun a => ?_
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        refine isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, ?_⟩
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        exact hq n _ a.2
      have h1 : (N (n + 1)).relIndex (N n) ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h2 : (N (n + 1) ⊓ N n).index ≠ 0 := by
        rw [← Subgroup.relIndex_mul_index (inf_le_right : N (n + 1) ⊓ N n ≤ N n), Subgroup.inf_relIndex_right]
        exact mul_ne_zero h1 ih.index_ne_zero
      haveI : (N (n + 1) ⊓ N n).FiniteIndex := ⟨h2⟩
      exact Subgroup.finiteIndex_of_le (inf_le_left : N (n + 1) ⊓ N n ≤ _)
  · intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    induction n with
    | zero => rw [h0]; trivial
    | succ n ih => rw [pow_succ, pow_mul]; exact hq n _ ih

theorem exists_continuous_extension_of_freeGroup {p h : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] (x : Ix h → O)
    (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (N : ℕ → Subgroup (FreeGroup (Ix h))) [∀ n, (N n).Normal] (ha : Antitone N)
    (hf : ∀ n, Finite (FreeGroup (Ix h) ⧸ N n) ∧ IsPGroup p (FreeGroup (Ix h) ⧸ N n))
    (hr : ∀ n, rel (FreeGroup.of ∘ .inl) (FreeGroup.of ∘ .inr) ∈ N n)
    {R : Type} [MetricSpace R] [CompleteSpace R] (c : FreeGroup (Ix h) → R) (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hc : ∀ n f g, f⁻¹ * g ∈ N n → dist (c f) (c g) ≤ δ n) :
    ∃ L : O → R, Continuous L ∧ ∀ f, L (FreeGroup.lift x f) = c f := by
  have hu := fun n => haveI := (hf n).1
    hs.2.2 _ (hf n).2 (QuotientGroup.mk' (N n) ∘ FreeGroup.of ∘ .inl) (QuotientGroup.mk' (N n) ∘ FreeGroup.of ∘ .inr)
      (by rw [← map_surface_relator₃]; exact (QuotientGroup.eq_one_iff _).2 (hr n))
  choose t ht using fun n => (hu n).exists
  have h1 : ∀ n f, t n (FreeGroup.lift x f) = QuotientGroup.mk f := by
    intro n f
    have : (t n).comp (FreeGroup.lift x) = QuotientGroup.mk' (N n) := by
      ext i
      rcases i with i | i
      · simpa using congrFun (ht n).2.1 i
      · simpa using congrFun (ht n).2.2 i
    exact DFunLike.congr_fun this f
  have h2 : ∀ m n, m ≤ n → ∀ a f, t n a = QuotientGroup.mk f → t m a = QuotientGroup.mk f := by
    intro m n hmn a f haf
    let j : FreeGroup (Ix h) ⧸ N n →* FreeGroup (Ix h) ⧸ N m := QuotientGroup.map _ _ (MonoidHom.id _) (ha hmn)
    have : t m = j.comp (t n) := by
      refine (hu m).unique (ht m) ⟨(ht n).1.comp j, ?_, ?_⟩
      · funext i; exact (congrArg j (congrFun (ht n).2.1 i)).trans rfl
      · funext i; exact (congrArg j (congrFun (ht n).2.2 i)).trans rfl
    rw [this, MonoidHom.comp_apply, haf]; rfl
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
end ProPGrothendieck.PadicSimpsonCocycles
