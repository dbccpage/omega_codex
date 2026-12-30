import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect

noncomputable section

namespace FormsAsCovers.Summit.Counted

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open scoped Pointwise Grand.Volume

theorem exists_graphs_eq {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Volume.Exact k] {S : SubField Ω} (l : k ≤ S) :
    ∃ (R : Type) (_ : OpField R) (c : R →ₒ Op Ω), range c = {a | S a.graph} :=
  have : Products S.lin := (Volume.Exact.hasProducts _ l).lin
  ⟨_, _, ofFEmb S.incl, Set.ext fun _ => (range_graph_iff _).symm.trans (by rw [S.range_incl]; rfl)⟩

theorem le_of_graphs {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Volume.Exact k] {S T : SubField Ω} (l : ∀ a, S (emb (Op k.lin) (Op Ω) a).graph)
    (h : ∀ a : Op Ω, S a.graph → T a.graph) : S ≤ T :=
  have : Products S.lin := (Volume.Exact.hasProducts k (k.range_incl.ge.trans (range_le_of_graphs l))).lin
  S.range_incl.ge.trans (range_le_of_graphs fun a => h _ (S.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩)))

variable {P P' : Type} {d n : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {W : Counted P} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}
  {ι : Type} [Fintype ι] (H : W.Fibres 𝓖 ι) (C : H.base.Small) (A : W.Atlas)

structure Split where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  π : W.E →+ E
  σ : E →+ W.E
  inv (φ) : π (σ φ) = φ
  zero : ∀ ψ ∈ lower H C, π ψ = 0
  sub (m) : ∀ ψ ∈ (A.piece m).V, ψ - σ (π ψ) ∈ lower H C
  onto (φ) : ∃ m, ∃ ψ ∈ (A.piece m).V, π ψ = φ
  B : Type
  [field : OpField B]
  [consts : Consts B W.F]
  range : range (emb B W.F) = Diagonal.True.field (emb _ W.F '' {a : Op W.Ω | H.wide a.graph} ∪ W.x '' {ψ | π ψ = 0})
  Δ : W.F →ₒ UltraPower W.F late
  old (a : Op W.Ω) : Δ (emb _ _ a) = .diag late (emb _ _ a)
  new (ψ) : Δ (W.x ψ) = .mk late fun ω => Line.rat W.K _ (Line.chi ω (π ψ)) * W.x (ψ - σ (π ψ))

attribute [instance] Split.group Split.module Split.countable Split.field Split.consts

section
variable {e : ℕ} {W : Source e} (H : W.Fibres 𝓖 ι)

theorem wide_base (a) : H.wide (ofFEmb H.hom.emb a).graph := H.le ((range_graph_iff _).2 ⟨a, rfl⟩)

theorem wide_const (a) : H.wide (emb W.K (Op W.Ω) a).graph :=
  let ⟨X, _, e⟩ := (H.hom.const _).1 (W.k.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩)); H.le ⟨X, trivial, e⟩

theorem below (i) : range (emb W.K W.F) ⊆ range (H.f i <| emb (Legs 𝓖) _ ·) :=
  range_subset_iff.2 fun a => (range_mono (W.k.range_incl.trans_le (H.const i)) ⟨a, rfl⟩).imp fun _ e => by
    rw [ofFEmb_comp] at e; exact (congrArg _ e).trans (W.scalars.adjoins.1 a)

end

instance : Nonempty (Split H C A) := by
  let E := ⨆ m, (A.piece m).V.map (lower H C).mkQ
  have : Countable E := Countable.to_subtype <| Submodule.coe_iSup_of_directed _ (Monotone.directed_le fun _ _ l => Submodule.map_mono (f := (lower H C).mkQ) (A.mono l)) ▸
    countable_iUnion fun m => .image (inferInstanceAs (Countable (A.piece m).V)) _
  obtain ⟨⟨p, left⟩, s, right⟩ := And.intro (LinearMap.exists_extend (.id (R := ℚ) (M := E))) ((lower H C).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _))
  replace left (φ : E) : p φ = φ := congr($left φ)
  replace right (φ) : (lower H C).mkQ (s φ) = φ := congr($right φ)
  let π := (p ∘ₗ (lower H C).mkQ).toAddMonoidHom
  let σ := (s ∘ₗ E.subtype).toAddMonoidHom
  obtain ⟨B, _, c, e⟩ := exists_subfield (s := emb _ W.F '' {a : Op W.Ω | H.wide a.graph} ∪ W.x '' {ψ | π ψ = 0}) _ (swaps_range W.K W.F)
    (range_subset_iff.2 fun a => subset_field _ (.inl ⟨_, wide_const H a, W.scalars.adjoins.1 a⟩)) (by
      rintro g _ (⟨a, m, rfl⟩ | ⟨ψ, m, rfl⟩)
      exacts [.inl ⟨g • a, by simpa using H.wide.perm_mem g m, map_smul ..⟩, .inr ⟨ψ, m, (W.scalars.scalar ..).symm⟩])
  let _ : Consts B W.F := ⟨c⟩
  obtain ⟨Δ, old, new⟩ := Variables.exists_point W.scalars π (.id _ - σ.comp π) fun a b e => by simp [e]
  exact ⟨E, π, σ, fun φ => (congrArg p (right φ)).trans (left φ), fun ψ m => (congrArg p ((lower H C).ker_mkQ.ge m)).trans p.map_zero, fun m ψ i => (lower H C).ker_mkQ.le
    ((map_sub ..).trans (sub_eq_zero.2 ((right _).trans (congrArg Subtype.val (left ⟨_, Submodule.mem_iSup_of_mem m ⟨ψ, i, rfl⟩⟩))).symm)),
    fun φ => ((Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ l => Submodule.map_mono (f := (lower H C).mkQ) (A.mono l))).1 φ.2).imp fun _ =>
      .imp fun _ => .imp_right fun k => (congrArg p k).trans (left φ), B, e, Δ, old, new⟩

namespace Split

variable {H C A} (S : Split H C A)

theorem wide_mem {a : Op W.Ω} (m : H.wide a.graph) : emb _ W.F a ∈ Set.range (emb S.B W.F) := S.range.ge (subset_field _ (.inl ⟨a, m, rfl⟩))

theorem x_mem {ψ} (e : S.π ψ = 0) : W.x ψ ∈ Set.range (emb S.B W.F) := S.range.ge (subset_field _ (.inr ⟨ψ, e, rfl⟩))

theorem le : Set.range (emb (C.Field H.hom) W.F) ⊆ .range (emb S.B W.F) :=
  S.range ▸ C.range_le _ (fun a => .inl ⟨_, wide_base H a, rfl⟩) fun ψ => .inr ⟨_, S.zero _ ⟨ψ, ψ.2, rfl⟩, rfl⟩

theorem fixed {a} (m : a ∈ Set.range (emb S.B W.F)) : S.Δ a = .diag late a := field_le (isSub_eq S.Δ.toRingHom (UltraPower.diag late).toRingHom) (by
  rintro _ (⟨a, -, rfl⟩ | ⟨ψ, e : _ = _, rfl⟩); exact S.old a
  exact (S.new ψ).trans (by simp [e, show ∀ ω, Line.chi ω (0 : S.E) = 1 from (Line.exists_chi S.E).choose_spec.2.1])) (S.range.le m)

theorem x_eq (ψ) : W.x ψ = W.x (S.σ (S.π ψ)) * W.x (ψ - S.σ (S.π ψ)) := by rw [← AddChar.map_add_eq_mul, add_sub_cancel]

abbrev product : Product (Legs 𝓖) (Op (Sht (matrices L) n)) S.B W.F ι where
  f := H.f
  E := S.E
  z φ := W.x (S.σ φ)
  scalar _ _ := W.scalars.scalar ..
  legs i a := S.wide_mem (H.le (H.legs i ((range_graph_iff _).2 ⟨a, by rw [ofFEmb_comp]; rfl⟩)))
  swaps i := (swaps_range W.K W.F).mono (below H i)
  top := top_unique fun a _ => field_le (isSub_field _) (union_subset (range_subset_iff.2 fun b => map_mem_field (emb (Op W.Ω) W.F)
      (s := {a | H.wide a.graph} ∪ ⋃ i, .range (ofFEmb (H.emb i)))
      (by rintro _ (m | ⟨_, ⟨i, rfl⟩, a, rfl⟩) <;> apply subset_field; exacts [.inl (.inl (S.wide_mem m)), .inr (mem_iUnion.2 ⟨i, a, rfl⟩)])
      ((field_eq_top _ (swaps_range W.K _) (range_subset_iff.2 fun a => subset_field _ (.inl (wide_const H a))) (by
          rintro g _ (m | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
          exacts [.inl (by simpa using H.wide.perm_mem g m), .inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩)])
        fun T h _ => H.top.ge.trans (sup_le (le_of_graphs W.k (wide_const H) fun a m => h a (.inl m)) (iSup_le fun i => range_le_of_graphs fun a =>
          h _ (.inr (mem_iUnion.2 ⟨i, a, rfl⟩)))) trivial).ge trivial))
    (range_subset_iff.2 fun ψ => mem_of_eq_of_mem (S.x_eq ψ) (Subring.mul_mem _ (subset_field _ (.inl (.inr ⟨_, rfl⟩))) (subset_field _ (.inl (.inl (S.x_mem (by simp [S.inv]))))))))
    (Variables.mem_field W.scalars a)
  apart i := by
    obtain ⟨T, wide, rest, apart⟩ := H.apart i
    obtain ⟨R, _, c, e⟩ := exists_graphs_eq W.k ((H.const i).trans ((H.legs i).trans (H.le.trans wide)))
    refine IsApart.mono (IsApart.scalars W.scalars (IsApart.mono apart e.le) (range_subset_iff.2 fun a => e.ge (wide (wide_const H a)))) (field_le (isSub_field _) ?_)
    rw [e, S.range]
    exact union_subset (union_subset (field_mono (union_subset_union (image_mono fun _ => (wide ·)) (image_subset_range ..))) (range_subset_iff.2 fun _ => subset_field _ (.inr ⟨_, rfl⟩)))
      (iUnion₂_subset fun j h => range_subset_iff.2 fun a => subset_field _ (.inl ⟨_, rest j h ((range_graph_iff _).2 ⟨a, rfl⟩), rfl⟩))
  rat := Line.rat W.K W.F
  Δ := S.Δ
  Δ_base a := S.fixed ⟨a, rfl⟩
  Δ_factor _ _ := S.old _
  Δ_scalar φ := by simp [S.new, S.inv]

theorem isBox {m j} {T : Finset W.E} (ne : T.Nonempty) (sub : ↑T ⊆ ((A.piece m).V : Set W.E)) (inj : InjOn (lower H C).mkQ T) : S.product.IsBox T.card (W.ratio j '' T) := by
  classical
  have one : InjOn S.π T := fun a x b y e => inj x y ((Submodule.Quotient.eq _).2 (by simpa [e] using sub_mem (S.sub m a (sub x)) (S.sub m b (sub y))))
  refine ⟨ne.card_pos, T.image S.π, (fun ψ => W.x (ψ - S.σ (S.π ψ)) * emb _ W.F (W.𝓚.unit (-ψ) j)) ∘ Function.invFunOn S.π T, Finset.card_image_of_injOn one,
    Finset.forall_mem_image.2 fun ψ i => ?_⟩
  rw [Function.comp_apply, one.leftInvOn_invFunOn i]
  exact ⟨(W.x.val_isUnit _).mul ((W.isUnit_unit ..).map _), by rw [map_mul, map_mul, S.old, S.fixed (S.x_mem (by simp [S.inv]))], ψ, i, by rw [← mul_assoc, ← S.x_eq]; rfl⟩

theorem near (Y : A.Places P') {D} {ε : ℝ} (c : Limit.IsConvex D) (q : 0 < ε) : ∀ᶠ N in Y.model.systems D,
    Under W.K ε N (Diagonal.True.field (.range (emb (C.Field H.hom) W.F) ∪ (.range S.product.z ∪ ⋃ i, .range (H.f i)))) :=
  eventually_near Y H C c q (subset_union_left.trans (subset_field _)) (S.product.copy_small _) (fun m ψ i => S.x_eq ψ ▸ mul_mem (subset_field _ (.inr (.inl ⟨_, rfl⟩)))
    (let ⟨φ, k, e⟩ := S.sub m ψ i; subset_field _ (.inl ⟨_, (C.emb_x _ ⟨φ, k⟩).trans (congrArg _ e)⟩))) fun i a => subset_field _ (.inr (.inr (mem_iUnion.2 ⟨i, a, rfl⟩)))

end Split

variable (P') in
structure IsGood : Prop where
  stage : ∃ m, (∀ ψ : C.V, H.hom.exp ψ ∈ (A.piece m).V) ∧
    Tendsto (emb (C.Field H.hom) W.F '' (C.chart.map (C.change H.hom)).base ·) late ((A.piece m).chart.variety.sections 0)
  out : ∃ 𝓣 : Filter (Set (Op (Sht (matrices L) n))), ∀ Y : A.Places P',
    (∀ i, ∀ η > 0, ∀ V ∈ Y.model.systems 0, ∃ C > 0, ∀ᶠ N in 𝓣, ∃ R μ, H.f i '' R ∈ V ∧ IsRay 𝓖 η C μ N R) ∧
    ∀ S : Split H C A, ∀ ε > 0, ∀ V ∈ Y.model.systems 0, ∀ T ∈ 𝓣, ∀ᶠ N in Y.model.systems 0, ∃ Q ∈ V, ∃ ν, S.product.IsBox ν Q ∧ ∃ (Q' : Finset W.F) (M : ι → Set _),
      Q'.card ≤ 2 * ν ∧ (∀ i, M i ∈ T) ∧ Under S.B ε (tens N Q) (tens Q' (tensAll (fun i => H.f i '' M i) Finset.univ.toList))

variable (P') in
theorem eventually_isGood : ∀ᶠ A in W.models, IsGood P' H C A := by
  obtain ⟨𝒩, sure, rays⟩ := exists_rays (P' := P') H
  obtain ⟨s, e⟩ := (Module.Finite.iff_fg.1 C.chart.finite).map H.hom.exp.toRatLinearMap
  filter_upwards [rays, eventually_boxes (P' := P') H C sure, eventually_models_pairwise_piece fun _ => C.eventually_base H.hom, s.eventually_all.2 fun ψ _ => eventually_mem W ψ]
    with A rays boxes base mem
  obtain ⟨m, pos, mem⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 mem)).exists
  replace mem (ψ : C.V) : H.hom.exp ψ ∈ (A.piece m).V := (e.ge.trans (Submodule.span_le.2 mem)) ⟨ψ, ψ.2, rfl⟩
  have basis := hasBasis_biInf_principal' (p := fun γ : ℝ => 0 < γ) (s := fun γ => {N | Variety.Cover.Tiny 𝓖.factor.H γ N ∧ ∃ m, 𝒩 N (A.piece m)})
    (fun a x b y => ⟨_, lt_min x y, fun _ => .imp_left (.weaken (min_le_left ..)), fun _ => .imp_left (.weaken (min_le_right ..))⟩) ⟨1, one_pos⟩
  refine ⟨⟨m, mem, base 0 m pos mem⟩, _, fun Y => ⟨fun i η q V v => (rays Y i η q V v).imp fun C => .imp_right fun h => basis.eventually_iff.2
    (h.imp fun _ => .imp_right fun h N ⟨t, m, k⟩ => h N m k t), fun S ε q V v T t => ?_⟩⟩
  obtain ⟨γ, z, sub⟩ := basis.mem_iff.1 t
  exact (boxes Y _ (lt_min q z) V v).mono fun N ⟨m, j, T, ⟨a, b, c⟩, v, Q, M, card, tiny, under⟩ => ⟨_, v, _, S.isBox a b c, Q, M, card,
    fun i => sub ⟨(tiny i).1.weaken (min_le_right ..), _, (tiny i).2⟩, (under.mono (min_le_left ..)).enlarge S.le⟩

variable {H C A} (Y : A.Places P')

theorem Atlas.Places.vol_num {m Q} (q : IsPolytope Q) : Y.model.vol (Q ∘ Y.model.val m) =
    W.numbers.num (.of (fun G => Q (G.comp (A.piece m).V.subtype.toAddMonoidHom)) ^ (d + 1)) / (d + 1).factorial :=
  (Y.vol_eq q).symm.trans (((A.piece m).chart.vol_eq q).trans (by rw [(A.piece m).numbers, Numbers.comap_num, map_pow, Chow.map_of _ q.toric]))

theorem exists_big {m} (mem : ∀ ψ : C.V, H.hom.exp ψ ∈ (A.piece m).V) {e : Fin 2 → C.V} (big : 0 < (C.chart.map (C.change H.hom)).variety.vol (Lower.cube e)) :
    ∃ c > 0, ∀ b : ℕ, c * b ^ 2 ≤ Y.model.vol (Y.model.first + (b : ℝ) • fun p => ∑ i, max (Y.val p (H.hom.exp (e i))) 0) := by
  have z := Lower.isPolytope_cube e
  have p := (A.piece 0).chart.polytope
  replace big := big.trans_eq ((C.chart.map _).vol_eq z)
  rw [div_pos_iff_of_pos_right (by positivity), show (C.chart.map _).numbers = _ from C.numbers, Numbers.comap_num, map_pow, Chow.map_of _ z.toric] at big
  obtain ⟨c, c0, late⟩ := Source.exists_lead H.lead (z.comp _) (fun _ => Lower.cube_nonneg e _) (p.comp _) (fun _ => (A.piece 0).chart.variety.H_nonneg _) big
    ((div_pos_iff_of_pos_right (by positivity)).1 (Y.model.vol_first.trans_eq (Y.vol_num p)))
  let f : C.V →+ (A.piece m).V := (H.hom.exp.comp C.V.subtype.toAddMonoidHom).codRestrict _ mem
  replace p := p.comp (Submodule.inclusion (A.mono m.zero_le)).toAddMonoidHom
  have q (b : ℕ) := p.add (Rat.cast_natCast (α := ℝ) b ▸ (z.comp f).ratCast_smul b.cast_nonneg)
  obtain ⟨k, late⟩ := eventually_atTop.1 late
  obtain ⟨a, a0, early⟩ := exists_pos_mul_lt Y.model.vol_first (k ^ 2)
  have mono (b : ℕ) := Free.vol_mono (X := Y.model) (Y.model.isConvex p) (Y.model.isConvex (q b)) fun _ => le_add_of_nonneg_right (mul_nonneg b.cast_nonneg (Lower.cube_nonneg e _))
  refine ⟨min a (c / (d + 1).factorial), by positivity, fun b => (le_total b k).elim (fun l => (mono b).trans' ?_) fun l =>
    le_of_le_of_eq ?_ (abs_of_pos (Y.model.vol_first.trans_le (mono b)))⟩
  · grw [min_le_left, mul_comm, show (b : ℝ) ^ 2 ≤ k ^ 2 by gcongr]; exact early.le
  grw [min_le_right, div_mul_eq_mul_div, late b l]
  exact ((congrArg abs (Y.vol_num (q b))).trans (by rw [abs_div, Nat.abs_cast]; rfl)).ge

abbrev IsGood.fibred (h : IsGood P' H C A) (S : Split H C A) : Fibred 𝓖 Y.model ι :=
  have values (i) : HasValues (Legs 𝓖) (H.f i) (range (emb (C.Field H.hom) W.F)) := (H.values i).map (emb _ W.F) (forall_mem_range.2 fun a => ⟨_, C.emb_compatibility _ a⟩)
  { Ω := C.Field H.hom
    L := S.B
    tower := C.tower _
    le := S.le
    V := C.V
    e := 2
    chart := C.chart.map (C.change H.hom)
    stage := h.stage.choose
    exp := (H.hom.exp.comp C.V.subtype.toAddMonoidHom).codRestrict _ h.stage.choose_spec.1
    maps := ⟨fun φ => (congrArg (emb (C.Field H.hom) W.F <| (C.change H.hom).hom ·) (C.x φ)).trans ((C.emb_x _ φ).trans ((A.piece _).x ⟨_, h.stage.choose_spec.1 φ⟩).symm),
      h.stage.choose_spec.2⟩
    box := (Lengths.exists_cube (C.chart.map (C.change H.hom)).variety).choose
    vol_box := (Lengths.exists_cube _).choose_spec
    big := exists_big Y h.stage.choose_spec.1 (Lengths.exists_cube _).choose_spec
    ratio := C.ratio _
    descends c q := ((S.near Y c (half_pos q)).and (Model.systems_finite _)).mono fun _ k _ m _ p =>
      (S.product.descends (isAmenable 𝓖 H.two) (C.consts_subset _) S.le (fun _ => ⟨_, rfl⟩) values k.1 k.2 p m).trans_eq (by ring)
    two := H.two
    dim := two_ne_zero
    T := S.product
    below := below H
    rat _ := ⟨_, rfl⟩
    values := values
    near := S.near Y
    𝓣 := h.out.choose
    rays := (h.out.choose_spec Y).1
    boxes := (h.out.choose_spec Y).2 S }

end FormsAsCovers.Summit.Counted
