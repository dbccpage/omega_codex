import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RightExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.WordExactness

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G A B ι : Type} {V V' : Values} {S T : Set G} {l : List ℕ} {ε : ℝ} {R : Rule A B} {L : Layout G A B} {y : FreeRing G}

theorem Stage.range_eq {X : ι → Ops G V} (s : Stage S B X) {i j k f g} (a : (X i).IsHom (X k) S f) (b : (X j).IsHom (X k) S g) (inj : Injective g)
    (e : f.range = g.range) : (s.map i k f).range = (s.map j k g).range := by
  let p := (LinearEquiv.ofInjective g inj).symm.toLinearMap ∘ₗ f.codRestrict g.range fun x => e.le ⟨x, rfl⟩
  have app (x) : g (p x) = f x := LinearEquiv.ofInjective_symm_apply (h := inj) ..
  have hom : (X i).IsHom (X j) S p := fun c m x => inj (by rw [app, a c m, b c m, app])
  rw [← LinearMap.ext (f := g ∘ₗ p) app, s.map_comp hom b]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (s.onto hom fun x => (e.ge ⟨x, rfl⟩).imp fun _ h => inj ((app _).trans h)))

abbrev Ops.mask (X : Ops G V) (T : Set G) : Ops G V := ⟨X.space, T.indicator X.op⟩

variable {X : Ops G V} {Y : Ops G V'}

theorem Layout.Valid.mask (v : L.Valid X) (T) : L.Valid (X.mask T) := fun m g n a => by
  by_cases i : g ∈ T <;> by_cases j : L.arr m a ∈ T <;> simp [i, j, v m g n a]

variable (R L l y ε X) in
def Adds (𝓛 : Set (Submodule V.R X.M)) : Prop := ∀ U ∈ 𝓛, ∀ U' ∈ 𝓛, ∀ (h : X.Stable U) (k : X.Stable U'), U' ≤ U →
  R.gauge L l y (h.piece k) + R.gauge L l y h.quot ≤ R.gauge L l y k.quot + ε

variable (L l S T X) in
structure Splits : Prop where
  valid : L.Valid X
  arrows : L.arrows l ⊆ T
  tag : ∀ g ∈ S, ∀ m ∈ l, L.tag m g = 1
  comm : ∀ g ∈ S, ∀ h ∈ T, Commute (X.op g) (X.op h)

theorem Splits.isHom (h : Splits S T l L X) (m : y ∈ polys S) : (X.mask T).IsHom (X.mask T) .univ (X.act y) := Ops.isHom_iff.2 fun g _ => by
  by_cases i : g ∈ T
  exacts [by simpa [i] using (commute_polys X.act m fun a k => by simpa using (h.comm a k g i).symm).symm, by simp [i]]

theorem Splits.stable (h : Splits S T l L X) {U} (m : Made S U) : (X.mask T).Stable (U X.tuple) := by
  induction m with
  | bot => exact .bot
  | top => exact .top
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b
  | map _ m a => exact a.map (h.isHom m)
  | comap _ m a => exact a.comap (h.isHom m)

variable (R L l S T X Y) in
structure Carries (F : Submodule V.R X.M → Submodule V'.R Y.M) : Prop extends Splits S T l L X where
  bot : F ⊥ = ⊥
  top : F ⊤ = ⊤
  sup {U U'} : (X.mask T).Stable U → (X.mask T).Stable U' → F (U ⊔ U') = F U ⊔ F U'
  map {U a} : (X.mask T).Stable U → a ∈ polys S → F (U.map (X.act a)) = (F U).map (Y.act a)
  quot {U} (h : (X.mask T).Stable U) ⦃y : FreeRing G⦄ : y ∈ polys T → R.gauge L l y h.quot = Y.space.len - Y.space.dim (F U ⊔ (Y.act y).range)
  piece {U U' W a} (_ : (X.mask T).Stable U) (k : (X.mask T).Stable U') (w : (X.mask T).Stable W) ⦃y : FreeRing G⦄ : y ∈ polys T → a ∈ polys S →
    W = U.map (X.act a) ⊔ U' → Y.space.dim (F U) - Y.space.dim (F (U ⊓ U'.comap (X.act a)) ⊔ (F U).map (Y.act y)) ≤ R.gauge L l y (w.piece k)

inductive Kind (X : Ops G V)
  | whole
  | sub {U} (h : X.Stable U)
  | quot {U} (h : X.Stable U)
  | piece {U U'} (h : X.Stable U) (k : X.Stable U')

@[reducible] def Kind.obj : Kind X → Ops G V | whole => X | sub h => h.sub | quot h => h.quot | piece h k => h.piece k

variable (R) in
theorem Splits.exists_carries (h : Splits S T l L X) : ∃ (V' : Values) (Y : Ops G V') (F : _), Y.type = R.type L l X ∧ Carries S T l R L X Y F := by
  have w := h.valid.mask T
  have v : ∀ i : Kind (X.mask T), L.Valid i.obj | .whole => w | .sub h => w.sub h | .quot h => w.quot h | .piece _ k => (w.quot k).sub _
  obtain ⟨s, runs⟩ := R.exists_runs l _ v
  let Y := s.word .whole X.op .of
  let F (U) : Submodule s.values.R Y.M := ⨆ k : (X.mask T).Stable U, (s.map (.sub k) .whole U.subtype).range
  have image {i : Kind (X.mask T)} {f U} (a : i.obj.IsHom (X.mask T) .univ f) (e : f.range = U) : F U = (s.map i .whole f).range :=
    have k : (X.mask T).Stable U := by simpa [e] using Ops.Stable.top.map a
    (iSup_pos k).trans (s.range_eq (j := .sub k) (k := .whole) a.mono k.subtype U.injective_subtype (e.trans U.range_subtype.symm)).symm
  have eq {U} (k : (X.mask T).Stable U) := image (i := .sub k) k.subtype U.range_subtype
  have ker {U} (k : (X.mask T).Stable U) : (s.map .whole (.quot k) U.mkQ).ker = F U :=
    (s.exact (i := .sub k) (j := .whole) (k := .quot k) k.subtype k.mkQ (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective).linearMap_ker_eq.trans (eq k).symm
  have late {y} (m : y ∈ polys T) : Y.act y = (s.word .whole (X.mask T).op .of).act y := hom_congr m fun g i => by simp [Y, i]
  have early {a} (m : a ∈ polys S) : Y.act a = s.map .whole .whole (X.act a) :=
    (runs.act_eq (i := .whole) h.valid (fun g m => (Set.indicator_of_mem (h.arrows m) _).symm) h.tag m).2
  refine ⟨_, Y, F, (runs.word .whole h.valid fun g m => (Set.indicator_of_mem (h.arrows m) _).symm).2, h, ?_, ?_, fun {U U'} a b => ?_, fun {U a} k m => ?_,
    fun {U} k y m => ?_, fun {U U' W a} u k w y m n e => ?_⟩
  · rw [image (i := .whole) .zero LinearMap.range_zero, s.map_zero, LinearMap.range_zero]
  · rw [image (i := .whole) .one LinearMap.range_id, s.map_id]; exact LinearMap.range_id
  · have same {W} (c : (X.mask T).Stable W) (e : W.map U'.mkQ = U.map U'.mkQ) :
        F W ⊔ F U' = (s.map (.piece a b) (.quot b) (Submodule.subtype _)).range.comap (s.map .whole (.quot b) U'.mkQ) := by
      rw [← ker b, ← Submodule.comap_map_eq, eq c, ← LinearMap.range_comp, ← s.map_comp (i := .sub c) (j := .whole) (k := .quot b) c.subtype b.mkQ,
        s.range_eq (i := .sub c) (j := .piece a b) (k := .quot b) (b.mkQ.comp c.subtype) (a.map b.mkQ).subtype (Submodule.injective_subtype _)
          (by rw [LinearMap.range_comp, W.range_subtype, e]; exact (Submodule.range_subtype _).symm)]
    rw [same a rfl, ← same (a.sup b) (by simp [Submodule.map_sup]), left_eq_sup, eq b, eq (a.sup b)]
    exact (congrArg LinearMap.range (s.map_comp (i := .sub b) (j := .sub (a.sup b)) (k := .whole) (f := Submodule.inclusion le_sup_right) (fun _ _ _ => rfl)
      (a.sup b).subtype)).trans_le (LinearMap.range_comp_le_range ..)
  · rw [image (i := .sub k) (U := U.map (X.act a)) ((h.isHom m).comp k.subtype) ((LinearMap.range_comp ..).trans (congrArg _ U.range_subtype)), eq k, early m, ← LinearMap.range_comp,
      s.map_comp (i := .sub k) (j := .whole) (k := .whole) k.subtype (h.isHom m).mono]
  · rw [← ker k, late m]
    exact (runs.gauge_eq (v (.quot k)) y).trans ((runs.isHom (v .whole) (v (.quot k)) k.mkQ).corank_eq (s.onto (i := .whole) (j := .quot k) k.mkQ U.mkQ_surjective) y)
  subst e
  have z := u.inf (k.comap (h.isHom n))
  let p : u.sub.M →ₗ[V.R] (w.piece k).M := (U'.mkQ ∘ₗ X.act a).restrict fun x i => ⟨_, Submodule.mem_sup_left ⟨x, i, rfl⟩, rfl⟩
  have hom : u.sub.IsHom (w.piece k) .univ p := fun g i x => Subtype.ext (k.mkQ.comp (h.isHom n) g i x)
  have onto : Surjective p := by
    rintro ⟨_, i⟩
    obtain ⟨_, ⟨x, j, rfl⟩, rfl⟩ := (by rw [Submodule.map_sup, U'.mkQ_map_self, sup_bot_eq] : (U.map (X.act a) ⊔ U').map U'.mkQ ≤ (U.map (X.act a)).map U'.mkQ) i
    exact ⟨⟨x, j⟩, rfl⟩
  have ex := (s.exact (i := .sub z) (j := .sub u) (k := .piece w k) (f := Submodule.inclusion inf_le_left) (fun _ _ _ => rfl) hom.mono
    (fun x => (Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U')).trans ⟨fun i => ⟨⟨x, x.2, i⟩, rfl⟩, fun ⟨t, e⟩ => e ▸ t.2.2⟩) onto).linearMap_ker_eq
  rw [runs.gauge_eq (v (.piece w k)), (runs.isHom (v (.sub u)) (v (.piece w k)) hom).corank_eq (s.onto (i := .sub u) (j := .piece w k) hom.mono onto), ex]
  have shrink {P Q : Mod ℤ s.values} (f : P.M →ₗ[s.values.R] Q.M) (K) : Q.dim f.range - Q.dim (K.map f) ≤ P.len - P.dim K := by
    rw [← Submodule.map_top, Mod.dim_map, Mod.dim_map, Mod.dim_top]
    linarith [P.dim_mono (inf_le_inf_right f.ker (le_top (a := K)))]
  refine le_of_eq_of_le ?_ (shrink (s.map (.sub u) .whole U.subtype) _)
  rw [eq u, eq z, late m, Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 4
  exacts [s.map_comp (i := .sub z) (j := .sub u) (k := .whole) (f := Submodule.inclusion inf_le_left) (fun _ _ _ => rfl) u.subtype,
    LinearMap.ext fun x => ((runs.isHom (v (.sub u)) (v .whole) u.subtype).act y x).symm]

theorem dim_inf_comap (W : Mod ℤ V) (f : Module.End V.R W.M) (U U') : W.dim (U ⊓ U'.comap f) = W.dim U + W.dim U' - W.dim (U.map f ⊔ U') := by
  have := Mod.dim_map f (U ⊓ U'.comap f)
  rw [inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap f), ← Submodule.map_inf_eq_map_inf_comap] at this
  linarith [W.dim_sup (U.map f) U', Mod.dim_map f U]

variable (X) in
def terms (s : Finset {U // Made S U}) : Set (Submodule V.R X.M) := (fun U : {U // Made S U} => U.1 X.tuple) '' s

theorem eventually_terms {U} (m : Made S U) : ∀ᶠ s : Finset {U // Made S U} in .atTop, ∀ ⦃V⦄ (X : Ops G V), U X.tuple ∈ terms X s :=
  (Filter.eventually_ge_atTop {⟨U, m⟩}).mono fun _ l _ _ => ⟨_, Finset.singleton_subset_iff.1 l, rfl⟩

theorem exists_near {U : Formula G} (m : Made S U) : ∃ C : ℝ, ∀ᶠ s : Finset {U // Made S U} in .atTop, ∀ ⦃R : Rule A B⦄ ⦃L l T V V' ε⦄ ⦃X : Ops G V⦄ ⦃Y : Ops G V'⦄ ⦃F⦄,
    Carries S T l R L X Y F → Adds l ε R L 0 (X.mask T) (terms X s) → F (U X.tuple) ≤ U Y.tuple ∧ Y.space.dim (U Y.tuple) ≤ Y.space.dim (F (U X.tuple)) + C * ε := by
  have key {R : Rule A B} {L l T V V' ε} {X : Ops G V} {Y : Ops G V'} {F 𝓛} (h : Carries S T l R L X Y F) (adds : Adds l ε R L 0 (X.mask T) 𝓛)
      {U U' a W W' c c'} (u : Made S U) (u' : Made S U') (m : a ∈ polys S) (p : F (U X.tuple) ≤ W ∧ Y.space.dim W ≤ Y.space.dim (F (U X.tuple)) + c * ε)
      (q : F (U' X.tuple) ≤ W' ∧ Y.space.dim W' ≤ Y.space.dim (F (U' X.tuple)) + c' * ε) (hi : (U.map a ⊔ U') X.tuple ∈ 𝓛) (lo : U' X.tuple ∈ 𝓛) :
      F (U X.tuple ⊓ (U' X.tuple).comap (X.act a)) ≤ W ⊓ W'.comap (Y.act a) ∧
        Y.space.dim (W ⊓ W'.comap (Y.act a)) ≤ Y.space.dim (F (U X.tuple ⊓ (U' X.tuple).comap (X.act a))) + (c + c' + 1) * ε := by
    have mono {U U'} (a : Made S U) (b : Made S U') (l : U X.tuple ≤ U' X.tuple) : F (U X.tuple) ≤ F (U' X.tuple) :=
      sup_eq_right.1 ((h.sup (h.stable a) (h.stable b)).symm.trans (congrArg F (sup_eq_right.2 l)))
    have z := u.inf (u'.comap m)
    have w := (u.map m).sup u'
    refine ⟨le_inf ((mono z u inf_le_left).trans p.1) (Submodule.map_le_iff_le_comap.1 <| (h.map (h.stable z) m).ge.trans <|
      (mono (z.map m) u' (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans q.1), ?_⟩
    have i := h.piece (h.stable u) (h.stable u') (h.stable w) (zero_mem _) m rfl
    have j := adds _ hi _ lo (h.stable w) (h.stable u') le_sup_right
    have k := Y.space.dim_mono ((h.sup (h.stable (u.map m)) (h.stable u')).trans_le (sup_le_sup ((h.map (h.stable u) m).trans_le (Submodule.map_mono p.1)) q.1))
    simp only [h.quot _ (zero_mem _), map_zero, Submodule.map_zero, LinearMap.range_zero, sup_bot_eq, Pi.sup_apply] at i j
    linarith [dim_inf_comap Y.space (Y.act a) W W', p.2, q.2]
  induction m with
  | bot => exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ h _ => by simp [h.bot]⟩
  | top => exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ h _ => by simp [h.top]⟩
  | sup u u' p q =>
    obtain ⟨⟨c, p⟩, c', q⟩ := And.intro p q
    refine ⟨c + c', (p.and q).mono fun _ k _ _ _ _ _ _ _ X Y F h adds => ?_⟩
    obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (k.1 h adds) (k.2 h adds)
    simp only [Pi.sup_apply, h.sup (h.stable u) (h.stable u'), Mod.dim_sup]
    exact ⟨sup_le_sup a c, by linarith [Y.space.dim_mono (inf_le_inf a c)]⟩
  | inf u u' p q =>
    obtain ⟨⟨c, p⟩, c', q⟩ := And.intro p q
    refine ⟨c + c' + 1, ?_⟩
    filter_upwards [p, q, eventually_terms ((u.map (one_mem _)).sup u'), eventually_terms u'] with _ p q hi lo _ _ _ _ _ _ _ X Y F h adds
    simpa only [map_one, Module.End.one_eq_id, Submodule.comap_id, Pi.inf_apply] using key h adds u u' (one_mem _) (p h adds) (q h adds) (hi X) (lo X)
  | @map _ y u m p =>
    refine p.imp fun _ p => p.mono fun _ p _ _ _ _ _ _ _ X Y F h adds => ?_
    obtain ⟨a, b⟩ := p h adds
    simp only [Formula.map, h.map (h.stable u) m, Mod.dim_map (A := Y.space)]
    exact ⟨Submodule.map_mono a, by linarith [Y.space.dim_mono (inf_le_inf_right (Y.act y).ker a)]⟩
  | comap u m p =>
    obtain ⟨c, p⟩ := p
    refine ⟨0 + c + 1, ?_⟩
    filter_upwards [p, eventually_terms ((Made.top.map m).sup u), eventually_terms u] with _ p hi lo _ _ _ _ _ _ _ X Y F h adds
    simpa only [Pi.top_apply, top_inf_eq, Formula.comap] using key (W := ⊤) (c := 0) h adds .top u m (by simp [h.top]) (p h adds) (hi X) (lo X)

theorem dim_congr {Y' : Ops G V} {r : ℝ} (e : Y.type = r • Y'.type) {U} (m : Made S U) : Y.space.dim (U Y.tuple) = r * Y'.space.dim (U Y'.tuple) := by
  obtain ⟨p, h⟩ := Ops.exists_system m
  rw [h, h]; exact congrFun e p

theorem made_mono {U : Formula G} (m : Made S U) (l : S ⊆ T) : Made T U := by
  induction m
  exacts [.bot, .top, .sup ‹_› ‹_›, .inf ‹_› ‹_›, .map ‹_› (polys_mono l ‹_›), .comap ‹_› (polys_mono l ‹_›)]

theorem made_univ {U : Formula G} (m : Made S U) : Made .univ U := made_mono m (Set.subset_univ _)

theorem exists_exact {U : Formula G} (m : Made S U) : ∃ (C : ℝ) (s : Finset {U // Made S U}), ∀ ⦃R : Rule A B⦄ ⦃L l T V V' ε y⦄ ⦃r : ℝ⦄ ⦃X : Ops G V⦄ ⦃Y : Ops G V'⦄,
    Splits S T l L X → 0 ≤ r → Y.type = r • R.type L l X → y ∈ polys T → Adds l ε R L 0 (X.mask T) (terms X s) → Adds l ε R L y (X.mask T) (terms X s) →
      Y.space.dim (U Y.tuple ⊓ (Y.act y).range) ≤ Y.space.dim ((U Y.tuple).map (Y.act y)) + r * (C * ε) := by
  obtain ⟨C, near⟩ := exists_near (A := A) (B := B) m
  obtain ⟨s, near, hi, lo⟩ := (near.and ((eventually_terms m).and (eventually_terms .bot))).exists
  refine ⟨C + 1, s, fun R L l T V V' ε y r X Y' splits pos e mem zero adds => ?_⟩
  obtain ⟨_, Y, F, eq, h⟩ := splits.exists_carries R
  rw [← eq] at e
  have x := dim_congr e ((made_univ m).inf (made_side (mem_polys y) true))
  have z := dim_congr e ((made_univ m).map (mem_polys y))
  refine x.trans_le (le_of_le_of_eq ?_ (congrArg (· + _) z.symm))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ pos
  obtain ⟨le, b⟩ := near h zero
  have i := h.piece (h.stable m) .bot (h.stable m) mem (one_mem _) (by simp [Module.End.one_eq_id])
  have j := adds _ (hi X) ⊥ (lo X) (h.stable m) .bot bot_le
  simp only [h.quot _ mem, map_one, Module.End.one_eq_id, Submodule.comap_id, inf_bot_eq, h.bot, bot_sup_eq] at i j
  change Y.space.dim (U Y.tuple ⊓ (Y.act y).range) ≤ Y.space.dim ((U Y.tuple).map (Y.act y)) + _
  linarith [Y.space.dim_sup (U Y.tuple) (Y.act y).range, Y.space.dim_mono (sup_le_sup_right le (Y.act y).range), Y.space.dim_mono (Submodule.map_mono (f := Y.act y) le)]

end FormsAsCovers.Summit.Far.Words
