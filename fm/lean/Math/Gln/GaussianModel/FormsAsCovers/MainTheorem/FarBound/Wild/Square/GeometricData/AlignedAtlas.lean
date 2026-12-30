import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.Basis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.AtlasRefinement

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d d₀ : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P₀ P' P ι : Type} [Graph.Meets d₀ P₀] [MulAction (Special n) P₀]
  [Graph.Meets d P'] [Divisors P] [Fintype ι] {W : Counted P₀} {W' : Counted P'} {B₀ : W'.Atlas}

theorem cone_of_comes {X X' : Summit.Model P d} {turn : (ι → Special n) → P → P} (R : Footed 𝓖 X turn) {K : Kind X'} (same : X.weak = X'.weak)
    (h : ∀ m φ, (X.val m · (R.map.exp m φ)) ∈ K.cone) {u} (c : R.Comes u) : u ∈ K.cone := Kind.limit_mem c.convex fun ε z => by
  obtain ⟨u, c, rfl⟩ := c
  obtain ⟨Q, q⟩ := R.model.exists_near c
  obtain ⟨m, l⟩ := ((R.map.near_pull q).3 ε z).exists
  exact ⟨_, Kind.polytope_mem (v := fun p => (X.val m p).comp (R.map.exp m)) (h m) (q.2 m), same ▸ l⟩

abbrev smallOf {X : Summit.Model P d} (B : Fibred 𝓖 X ι) := range (emb B.Ω X.F)

abbrev fibreOf {X : Summit.Model P d} (B : Fibred 𝓖 X ι) := B.T.f

section
variable (H : W.Fibres 𝓖 Unit) (H' : W'.Fibres 𝓖 ι) (Y : B₀.Places P)

structure Suits (B : W'.Atlas) : Prop where
  dense {D : P → ℝ} : IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, |Q ((Y.val p).comp (B.piece n).V.subtype.toAddMonoidHom) - D p| ≤ ε * Y.weak p
  vol_eq {n Q} : IsPolytope Q → (B.piece n).chart.variety.vol Q = Y.vol fun p => Q ((Y.val p).comp (B.piece n).V.subtype.toAddMonoidHom)

structure Power (turn : (ι → Special n) → P → P) where
  f : ι → W.Hom W'.toSource
  beside (i) : Beside H H' i (f i)
  pr : ι → P → P₀
  sym : (ι → Special n) → W'.Hom W'.toSource
  total : W.Atlas
  toSlow (i) : total.model.Hom Y.model (· ∘ pr i)
  pr_action (g i p) : pr i (turn g p) = (g i)⁻¹ • pr i p
  injective ⦃p q⦄ : (∀ i, pr i p = pr i q) → p = q
  val_exp (i p ψ) : Y.val p ((f i).exp ψ) = W.val (pr i p) ψ
  back (i) : ∃ C > 0, ∀ p, ∃ x, pr i x = p ∧ Y.weak x ≤ C * Graph.weak p
  exp_inclusion (i ψ) : (f i).exp ((port H ()).exp ψ) = (port H' i).exp ψ
  apart {i j} : j ≠ i → ∀ ψ, (f j).exp ψ (H'.index i) = 0
  proj_base (i) {ψ : W'.E} : ψ (H'.index i) = 0 → (beside i).proj ψ (H.index ()) = 0
  base (φ i) : H'.hom.exp φ (H'.index i) = 0
  isLabel (g) : H'.IsLabel (fun i => resGL n (g i).toGL) (sym g).emb
  const (g a) : (sym g).change.j a = a
  one : (sym 1).change.hom = .id _
  mul (g h) : (sym (g * h)).change.hom = (sym g).change.hom.comp (sym h).change.hom
  wide {i j : ι} : i ≠ j → ∀ g (a : Op W'.Ω), H'.wide a.graph → ofFEmb (sym g).emb a = a
  sym_low (g : ι → Special n) {ψ : W'.E} : (∀ i, g i = 1 ∨ ψ (H'.index i) = 0) → (sym g).exp ψ = ψ
  sym_inclusion (g i) (ψ : Exponent n) : (sym g).exp ((port H' i).exp ψ) = (port H' i).exp (resGL n (g i).toGL • ψ :)
  val_sym (g p ψ) : Y.val p ((sym g).exp ψ) = Y.val (turn g p) ψ
  bound (g) : ∃ C > 0, ∀ p, Y.weak (turn g p) ≤ C * Y.weak p

variable {Y} {turn : (ι → Special n) → P → P}

structure IsSlow (C : H'.base.Small) (R : Footed 𝓖 Y.model turn) (G : Outline R.ready.B) : Prop where
  grounds : Grounds R G
  factor (i a) : fibreOf R.ready.B i a = H'.f i a
  small : smallOf R.ready.B = range (emb (C.Field H'.hom) W'.F)
  mem (ψ : C.V) : H'.hom.exp ψ ∈ exponents B₀
  mem_iff (φ) : φ ∈ G.E ↔ ∀ i, (port H' i).exp φ ∈ exponents B₀
  x (i φ) : G.x i φ = W'.x ((port H' i).exp φ.1)
  low : G.low = W'.x '' {ψ ∈ exponents B₀ | ∀ i, ψ (H'.index i) = 0}
  lower {ψ : W'.E} : (∀ i, ψ (H'.index i) = 0) → R.Comes (Y.val · ψ)
  exp (m φ i) : (R.map.exp m φ).1 (H'.index i) = 0

variable {H'} in
theorem IsSlow.bottom_le {C} {R : Footed 𝓖 Y.model turn} {G} (S : IsSlow H' C R G) {s : Set W'.F} (a : ∀ a, emb (Op W'.Ω) _ (ofFEmb H'.hom.emb a) ∈ s)
    (b : ∀ ψ ∈ exponents B₀, (∀ i, ψ (H'.index i) = 0) → W'.x ψ ∈ s) (base : ∀ φ i, H'.hom.exp φ (H'.index i) = 0) : G.bottom ⊆ field s :=
  union_subset (S.low.le.trans (image_subset_iff.2 fun _ m => subset_field _ (b _ m.1 m.2))) (S.small.le.trans (C.range_le H'.hom a fun ψ => b _ (S.mem ψ) (base _)))

variable {B : W'.Atlas} (s : Suits Y B)

abbrev Suits.places : B.Places P := { Y with dense := s.dense, vol_eq := s.vol_eq }

abbrev Suits.charts : Charts s.places.model := letI X := Y.model; @Charts.mk _ _ _ _ X.E X.group X.module X.chart X.val X.unit X.mono X.dense X.vol_eq

theorem Suits.sends {f : W'.Hom W'.toSource} {ρ l} (h : Whole.EventuallyMapsCharts B₀ B f) (maps : ∀ᶠ k in l, f.Maps (B₀.piece k) (B.piece k)) (const : ∀ a, f.change.j a = a)
    (convex : ∀ {u}, IsConvex u → IsConvex (u ∘ ρ)) (val : ∀ p ψ, Y.val p (f.exp ψ) = Y.val (ρ p) ψ) (bound : ∃ C > 0, ∀ p, Y.weak (ρ p) ≤ C * Y.weak p) :
    Sends s.charts l f.change.hom ρ := by
  have this (k) : ∃ (c : Change W'.K W'.F W'.K W'.F) (e : Y.model.E k →+ s.places.model.E k), (Y.model.chart k).Maps (s.places.model.chart k) c.hom e ∧ (∀ a, c.j a = a) ∧
      (f.Maps (B₀.piece k) (B.piece k) → c.hom = f.change.hom ∧ ∀ ψ, (s.places.model.val k · (e ψ)) = (Y.model.val k · ψ) ∘ ρ) := by
    by_cases l : f.Maps (B₀.piece k) (B.piece k)
    exacts [⟨_, l.exp, l.chart, const, fun _ => ⟨rfl, fun _ => funext fun _ => val ..⟩⟩, ⟨_, _, (h.le k).chart, Whole.isMove_same.j, (absurd · l)⟩]
  choose c e chart fix late using this
  exact ⟨⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, convex⟩, c, e, chart, Nat.hyperfilter_le_atTop (h.maps.mono fun k m => (late k m).2), bound⟩, maps.mono (late · · |>.1), fix⟩,
    fun a => (f.change.const a).trans (congrArg _ (const a)), fun k => (h.each k).imp fun _ m => ⟨m.exp, m.chart, fun _ _ => val ..⟩⟩

end

variable [NeZero (2 * frank n - 2)] (c : Polytopes.Ready L n) (H : W.Fibres c.𝓖 Unit) (χ : P₀ → Chain n) (C : H.base.Small) (j : c.M.X.F →ₒ W.F) (e : c.V →+ Exponent n)

variable (ι) in
def EventuallyHostsWithLines (m : ℕ) : Prop := ∀ (P : Type) [Divisors P] (d : ℕ), ∀ᶠ A₀ in W.models, ∀ᶠ A in W.models, ∀ (good : IsGood P₀ H C A) (R) {X : Summit.Model P (d + 1)}
  {F : Fibred c.𝓖 X ι} {i π K} (k : Core (good.fibred A.places R) F i π K) (f : A₀.model.Hom X (· ∘ π)), f.change.hom = k.change.hom →
    (∀ m (ψ : (A.piece m).V), ψ.1 ∈ range ((port H ()).exp <| e ·) → k.Shares m ψ) → (∀ ψ : C.V, (fun p => W.val (π p) (H.hom.exp ψ.1)) ∈ K.cone) → legs χ ∘ π ∈ K.cone →
      HostsAfterLines c i (c.Θ.Q χ) j m k

variable {c H χ C j e}

theorem EventuallyHostsWithLines.all (h : EventuallyHostsWithLines ι c H χ C j e 0) : ∀ m, EventuallyHostsWithLines ι c H χ C j e m
  | 0 => h
  | m + 1 => fun P _ d => (h.all m (P × ℝ) (d + 1)).mono fun _ h => h.mono fun _ h good R X _ _ _ _ k f same shares base legs => h good R k.line (andLine f)
    (OpHom.ext fun a => congrArg (old X) (DFunLike.congr_fun same a)) (shares · · · |>.line) (Kind.fst_mem <| base ·) (Kind.fst_mem legs)

variable {sym : Special n → W.Hom W.toSource} {H' : W'.Fibres c.𝓖 ι} {Y : B₀.Places P} {turn : (ι → Special n) → P → P} {R : Footed c.𝓖 Y.model turn} {G : Outline R.ready.B}
  {C' : H'.base.Small} {Λ : Subgroup (Special n)}

variable (c Λ) in
structure ExtendsSlowerAtlas (Γ : Set (Special n)) (𝓡 : Set (Set (Op (Sht (matrices L) n)))) (E : Submodule ℚ (Exponent n)) : Prop where
  countable : Countable Λ
  labels : Γ ⊆ Λ
  blur (g : Special n) : resGL n g.toGL ∈ c.𝔾 → g ∈ Λ
  sways : ∃ θ : c.V, Join.AbsorbsTranslations θ.1 (c.γ 0).1
  absorbs : Absorbs c.toSetup 𝓡
  sub : ∀ ψ ∈ E, ψ.val ∈ c.V
  early : ∃ Θ : Thetas n, c.Θ.γ = Θ.γ ∧ ∀ φ ∈ range (fun x : c.𝔾 × ℕ => x.1.1 • Θ.γ x.2) ∪ ⋃ j, Θ.Φ j, ∃ ψ ∈ E, Θ.γ 0 + ψ.val = φ

variable (T : Whole.IsTotal H χ sym) (N : Power H H' Y turn) (S : IsSlow H' C' R G) (later : ExtendsSlowerAtlas c Λ R.Γ G.𝓡 G.E) (label : ∀ g, R.label g = (N.sym g).change.hom)

set_option maxHeartbeats 1600000

include S in
theorem Power.comes (i ψ) : R.Comes fun p => W.val (N.pr i p) (H.hom.exp ψ) := by
  simpa only [N.val_exp] using S.lower (ψ := (N.f i).exp (H.hom.exp ψ)) fun k => (em (i = k)).elim (· ▸ (N.beside i).base ψ) (N.apart · _)

variable (j) in
abbrev Power.lower (A₂ : W.Atlas) {A₁ : W.Atlas} (good : IsGood P₀ H C A₁) : Lower ι c Y.model :=
  haveI scalar (g i ψ) : (N.sym g).change.hom (G.x i ψ) = W'.x ((port H' i).exp (resGL n (g i).toGL • ψ.1 :)) :=
    (congrArg _ (S.x i ψ)).trans (((N.sym g).change_x _).trans (congrArg _ (N.sym_inclusion ..)))
  { later with
    P₀, χ, turn, total := N.total.model, second := A₂.model, own := A₁.places.model, shtukas := T.shtukas _, χ_smul := T.χ_smul, low := T.low, labels := Λ
    convex_smul g _ c := by simpa using (T.move g⁻¹).convex c
    lift := (Whole.exists_lift c later.blur).choose, res_lift := (Whole.exists_lift c later.blur).choose_spec, below := good.fibred A₁.places someSplit, into := j
    pr := N.pr, toSlow := N.toSlow, pr_action := N.pr_action, footed := R, footed_le := later.labels, outline := G, grounds := S.grounds
    turn_one := funext fun _ => N.injective (by simp [N.pr_action])
    turn_mul _ _ := funext fun _ => N.injective (by simp [N.pr_action, mul_smul])
    comes_legs i := by
      obtain ⟨_, ⟨s, ne, rfl⟩, t, z, e⟩ := T.legs
      exact (congrArg R.Comes (funext fun p => .trans (by simp) (congrFun e (N.pr i p)))).mp (Footed.Comes.smul (R := R)
        (Finset.sup'_mem {u | R.Comes u} (fun _ a _ => Footed.Comes.sup (R := R) a) s ne (fun ψ p => W.val (N.pr i p) (H.hom.exp ψ)) fun ψ _ => N.comes S i ψ) z)
    label_one := (label 1).trans N.one
    label_mul g h := by rw [label, label, label]; exact N.mul g h
    comes_chart i φ := N.comes S i φ.1
    label_base g a m := (DFunLike.congr_fun (label g) a).trans <| field_le (s := {a | (N.sym g).change.hom a = a}) (isSub_eq (N.sym g).change.hom.toRingHom (.id _)) (fun _ => id) <|
      field_le (isSub_field _) (S.bottom_le (s := {a | (N.sym g).change.hom a = a})
      (fun _ => ((N.sym g).change_emb _).trans (congrArg _ (Op.graph_inj.1 (by simp [(N.isLabel g).base]))))
      (fun _ _ z => ((N.sym g).change_x _).trans (congrArg _ (N.sym_low g (.inr <| z ·)))) N.base) m
    label_f g i a := congr($(label g) $(S.factor i a)).trans <| .trans (((N.sym g).change_emb _).trans (congrArg (emb _ W'.F) (Op.graph_inj.1 (by simp [(N.isLabel g).factor]))))
      (S.factor i _).symm
    label_other {g i} ψ e := (DFunLike.congr_fun (label g) _).trans ((scalar g i ψ).trans (.trans (by simp [e]) (S.x i ψ).symm))
    chart_x i ψ := (Whole.eventually_exponent.1 ((S.mem_iff _).1 ψ.2 i)).mono fun m k => ⟨⟨_, k⟩, fun a => ((B₀.piece m).x _).trans
      ((congrArg _ (map_rat_smul (port H' i).exp a ψ.1).symm).trans (S.x i (a • ψ)).symm), funext fun p => (congrArg _ (N.exp_inclusion ..).symm).trans ((N.val_exp ..).trans (T.val ..))⟩
    terms g i := let ⟨_, same, early⟩ := later.early; by simpa only [← c.terms, same] using! early _ (.inl ⟨(g, i), rfl⟩)
    hodge a one := by
      obtain ⟨Θ, same, early⟩ := later.early
      obtain ⟨s, theta, V, most, vertex⟩ := Whole.exists_hodge (T.shtukas N.total) (congrFun same 0) (fun j φ m => same ▸ early φ (.inr (mem_iUnion_of_mem j m))) one
      refine ⟨s, c.terms 0 ▸ theta, fun m => (most m).mono fun p => le_max_of_le_left (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one.le)) _)⟩
      obtain ⟨ψ, i, e⟩ := vertex p
      exact e.trans_le (Whole.vertex_le (fun (ψ : G.E) p => -(χ p).val ψ) i p) }

theorem Power.eventually_basis (E : Whole.IsAveragedEmbedding c H χ C j e) (welcomes : EventuallyHostsWithLines ι c H χ C j e 0) (o : ι) {r other} (eq : r = 0 ∨ ∃ i ≠ o, r = majorant ∘ N.pr i)
    (sized : ∀ A₂ A₁ (good : IsGood P₀ H C A₁), (N.lower j T S later label A₂ good).Sized c o _ r other)
    (deep : ∀ᶠ B in W'.aligned, ∀ s : Suits Y B, ∀ E ∈ (rest s.places (H'.index o)).cone, ∃ x ≥ (0 : ℝ), s.places.model.Effective (x • (r + R.size) - E)) :
    ∀ᶠ B in W'.aligned, ∀ s : Suits Y B, ∃ (A₂ A₁ : _) (good : IsGood P₀ H C A₁), Nonempty (Basis c o s.places.model s.charts (N.lower j T S later label A₂ good) r) := by
  have := c.M.countable; have := later.countable; have := G.count.1; have := G.count.2
  have count {P d} [Graph.Meets d P] {W : Counted P} (A : W.Atlas) : (exponents A : Set W.E).Countable :=
    (countable_iUnion fun m => (inferInstanceAs (Countable (A.piece m).V) : ((A.piece m).V : Set W.E).Countable)).mono fun _ m => mem_iUnion.2 (Whole.eventually_exponent.1 m).exists
  obtain ⟨A₂, systems⟩ := (Kept.eventually_systems (P' := P₀) H () G.E G.𝓡).exists
  let V := Submodule.span ℚ ((N.beside o).proj '' {ψ ∈ ↑(exponents B₀) ∪ ⋃ i, (N.f i).exp '' exponents A₂ | ψ (H'.index o) = 0})
  have span (s : Set W.E) (h : s.Countable) : Countable (Submodule.span ℚ s) := by
    have := h.to_subtype; rw [← Subtype.range_val (s := s)]; infer_instance
  have : Countable V := span _ ((((count B₀).union (countable_iUnion fun i => (count A₂).image (N.f i).exp)).mono (sep_subset ..)).image _)
  obtain ⟨t, inj, trivial⟩ := T.trivialUnits
  obtain ⟨h⟩ := nonempty_hotel (V := V) (Submodule.span_le (p := H.hom.exp.toRatLinearMap.range) |>.2 (image_subset_iff.2 fun ψ m => (T.base _).2 (N.proj_base o m.2)))
    (fun ψ => (T.base _).1 ⟨ψ, rfl⟩) inj trivial
  obtain ⟨A', hosts⟩ := (eventually_countable_forall.2 (welcomes.all · P d)).exists
  let φ := (N.f o).after h.hom
  have own (ψ) : φ.exp ((port H ()).exp ψ) = (port H' o).exp ψ := 
    (congrArg (N.f o).exp (show h.exp ((port H ()).exp ψ) = (port H ()).exp ψ by rw [← (port H ()).inv ψ, (port H ()).same, h.own])).trans (N.exp_inclusion ..)
  have val (p ψ) : Y.val p (φ.exp ψ) = W.val (N.pr o p) ψ := (N.val_exp ..).trans (h.val ..)
  have factor {i f} (b : Beside H H' i f) (a) : f.change.hom (H.f () a) = fibreOf R.ready.B i a :=
    ((f.change_emb _).trans (congrArg (emb _ W'.F) (Op.graph_inj.1 (by simp [← b.factor])))).trans (S.factor i a).symm
  have blur (v) : φ.change.hom (j (c.M.x v)) = W'.x ((port H' o).exp (e v)) := by rw [E.hom_x, φ.change_x, own]
  filter_upwards [deep, N.total.eventually_maps (N.f o), A'.eventually_maps φ, eventually_all.2 (A₂.eventually_maps <| N.f ·), aligned_le (eventually_isGood P H' C'),
    aligned_le ((h.after (N.beside o)).eventually_wide P C), Whole.eventually_eventuallyMapsCharts B₀ fun g : ι → Λ => N.sym (g ·),
    aligned_le (eventually_countable_forall.2 fun x : Λ × c.V => W'.eventually_mem ((port H' o).exp (resGL n x.1.1.toGL • e x.2 :)))] with B deep total first second good' core outruns has s
  let f : A'.model.Hom s.places.model (· ∘ N.pr o) := ⟨(N.toSlow o).isPull, φ.change, (first · |>.exp), (first · |>.chart), fun _ _ => funext fun _ => val .., (N.toSlow o).weak⟩
  let g (i) : A₂.model.Hom s.places.model (· ∘ N.pr i) :=
    ⟨(N.toSlow i).isPull, (N.f i).change, (second i · |>.exp), (second i · |>.chart), fun _ _ => funext fun _ => N.val_exp .., (N.toSlow i).weak⟩
  have cone (m ψ) : (Y.model.val m · (R.map.exp m ψ)) ∈ (rest s.places (H'.index o)).cone := val_mem_rest s.places (((outruns 1).le m).mem (R.map.exp m ψ).2) (S.exp m ψ o)
  have comes {u} := cone_of_comes (u := u) (X' := s.places.model) (K := rest s.places (H'.index o)) R rfl cone
  have others (i) (ne : i ≠ o) (A) (cv : IsConvex A) : A ∘ N.pr i ∈ (rest s.places (H'.index o)).cone :=
    Kind.pull_mem (K' := rest s.places _) (g i) (fun m ψ _ => ((second i m).chart.x ψ).symm ▸ rest_is s.places (N.apart ne ψ.1) _) (Kind.mem_all cv)
  have mem : r ∈ (rest s.places (H'.index o)).cone := by obtain rfl | ⟨i, ne, rfl⟩ := eq; exacts [zero_mem _, others i ne _ Divisors.majorant_mem]
  obtain ⟨A₁, hosts, good, core⟩ := ((eventually_countable_forall.2 hosts).and ((eventually_isGood P₀ H C).and (core A'))).exists
  obtain ⟨k, change, sub⟩ := core good someSplit C' good' someSplit s.places _ f rfl val (N.back o)
    ⟨_, Divisors.majorant_mem, _, add_mem mem (comes R.comes_size), (sized A₂ A₁ good).le⟩
  let Γ := emb (Op W'.Ω) W'.F '' {a | H'.wide a.graph ∧ ∀ g, ofFEmb (N.sym g).emb a = a} ∪
    W'.x '' {ψ ∈ ↑(exponents B₀) ∪ ⋃ i, (N.f i).exp '' exponents A₂ | ψ (H'.index o) = 0} ∪ ⋃ i ≠ o, range (H'.f i)
  have scalar {ψ} (m : ψ ∈ ↑(exponents B₀) ∪ ⋃ i, (N.f i).exp '' exponents A₂) (z : ψ (H'.index o) = 0) : W'.x ψ ∈ Γ := .inl (.inr ⟨ψ, ⟨m, z⟩, rfl⟩)
  replace blur (v) : k.change.hom (j (c.M.x v)) = _ := change ▸ blur v
  have moved (g v) : R.label g (k.change.hom (j (c.M.x v))) = W'.x ((port H' o).exp (resGL n (g o).toGL • e v :)) :=
    congr($(label g) $(blur v)).trans (((N.sym g).change_x _).trans (congrArg _ (N.sym_inclusion ..)))
  refine ⟨A₂, A₁, good, ⟨{
    other, sized := sized .., toModel := g, fibred := _, kind := _, core := k, mem_cone := cone, mem_rest := ⟨mem, others⟩, deep := deep s, covered := Γ
    same := same_hom (W := W') ▸ s.sends (outruns 1).same (.of_forall (outruns 1).le) Whole.isMove_same.j id (fun _ _ => rfl) ⟨1, one_pos, fun _ => (one_mul _).ge⟩
    shift {g} m := (label g).symm ▸ s.sends (outruns (⟨_, m ·⟩)) (outruns (⟨_, m ·⟩)).maps (N.const g) (R.pulls g ·) (N.val_sym g) (N.bound g)
    hostsAfterLines_core m := hosts m good someSplit k f (congrArg (·.hom) change.symm) (fun m ψ ⟨v, i⟩ => (has (1, v)).exists.elim fun l mem =>
      Core.shares change val (k := l) (mem_of_eq_of_mem ((congrArg φ.exp i.symm).trans ((own _).trans (by simp))) mem)) (fun _ => comes (N.comes S o _))
        (comes ((N.lower j T S later label A₂ good).comes_legs o))
    covered_le := field_le (isSub_range (@emb k.Λ W'.F _ _ k.consts).toRingHom) (Subset.trans (union_subset_union_left _ (union_subset_union (image_mono fun _ m => m.1)
      (image_mono fun ψ m => (congrArg (someSplit : Split H C A₁).π (h.zero _ (Submodule.subset_span ⟨ψ, m, rfl⟩))).trans (map_zero _)))) sub)
    faster := ⟨⟨(.inl ⟨·, fun _ => rfl⟩), id⟩, (same W').change, ((outruns 1).le · |>.exp), ((outruns 1).le · |>.chart), fun _ _ => rfl, 1, one_pos, fun _ => (one_mul _).ge⟩
    toFast := ⟨(N.toSlow o).isPull, (N.f o).change, (total · |>.exp), (total · |>.chart), fun _ _ => funext fun _ => N.val_exp .., (N.toSlow o).weak⟩
    label_covered {g} one a m := (DFunLike.congr_fun (label g) a).trans <| by
      obtain (⟨a, m, rfl⟩ | ⟨ψ, m, rfl⟩) | m := m
      · exact ((N.sym g).change_emb a).trans (congrArg _ (m.2 g))
      · exact ((N.sym g).change_x ψ).trans (congrArg _ (N.sym_low g fun i => (ne_or_eq i o).imp (one i) fun e : i = o => by subst e; exact m.2))
      obtain ⟨i, ne, a, rfl⟩ := mem_iUnion₂.1 m
      exact ((N.sym g).change_emb _).trans (congrArg (emb _ W'.F) (Op.graph_inj.1 (by simp [(N.isLabel g).factor, one i ne])))
    lower_le := S.bottom_le (s := Γ) (fun a => .inl (.inl ⟨_, ⟨H'.le ((range_graph_iff _).2 ⟨a, rfl⟩), fun g => Op.graph_inj.1 (by simp [(N.isLabel g).base])⟩,
      rfl⟩)) (fun _ m z => scalar (.inl m) (z o)) N.base
    other_le i ne := ⟨fun ψ => mem_of_eq_of_mem (S.x i ψ) (subset_field _ (scalar (.inl ((S.mem_iff _).1 ψ.2 i)) (N.exp_inclusion i ψ.1 ▸ N.apart ne _))), fun m => ?_⟩
    systems i ε p := (systems A₂.places ε p).imp fun _ => .imp_right fun h s => (h s).mono fun _ h R m tiny => ⟨_, h R m tiny, ?_⟩
    hom_emb a := congr(($change).hom $(E.hom_emb a)).trans (factor (h.after (N.beside o)) a)
    hom_x ψ := (blur _).trans (.trans (by rw [E.exp_eq _ ψ.1 rfl]) (S.x o ψ).symm)
    label_x {g} γ v ψ lift same := (moved g v).trans (.trans ?_ ((congrArg (k.change.hom <| j ·) (c.M.hom_x ..)).trans (blur _)).symm)
    scalar {g v} m theta := (has (⟨_, m⟩, v)).exists.imp fun l i => ⟨⟨_, i⟩, fun a => ((B.piece l).x _).trans (.trans (by simp [map_rat_smul, smul_comm _ a]) (moved g _).symm),
      funext fun p => (congrArg _ (N.sym_inclusion g o (e v)).symm).trans (show Y.val p _ = _ by rw [N.val_sym, ← N.exp_inclusion, N.val_exp, E.val theta, N.pr_action])⟩ }⟩⟩
  · have x (ψ : (A₂.piece m).V) : (N.f i).change.hom (W.x ψ) ∈ field Γ :=
      mem_of_eq_of_mem ((N.f i).change_x _) (subset_field _ (scalar (.inr (mem_iUnion_of_mem i ⟨_, Submodule.mem_iSup_of_mem m ψ.2, rfl⟩)) (N.apart ne _)))
    refine ((A₂.piece m).exists_terms.choose_spec 1 one_pos).mono fun l terms Q => ?_
    rintro _ ⟨_, ⟨_, ⟨ψ, -, rfl⟩, b, mem, rfl⟩, rfl⟩
    obtain ⟨p, -, rfl⟩ := terms.2 b mem
    refine mem_of_eq_of_mem ((map_mul ..).trans (congrArg₂ (· * ·) (congrArg _ ((A₂.piece m).x ψ)) (map_mul ..))) ((field Γ).mul_mem (x ψ) ((field Γ).mul_mem (x p.1)
      (map_mem_field ((N.f i).change.hom.comp (emb (Op W.Ω) W.F)) ?_ ((field_wide H).ge (Subring.mem_top p.2)))))
    rintro a (m | ⟨_, ⟨_, rfl⟩, a, rfl⟩) <;> apply subset_field
    · have wide : H'.wide (ofFEmb (N.f i).emb a).graph := by simpa using (N.beside i).wide _ m
      exact .inl (.inl ⟨_, ⟨wide, (N.wide ne · _ wide)⟩, ((N.f i).change_emb a).symm⟩)
    exacts [.inr (mem_iUnion₂.2 ⟨i, ne, a, ((factor (N.beside i) a).trans (S.factor i a)).symm⟩)]
  · simp only [Kept.thin, Variety.image_tens, image_image, map_mul]
    exact congrArg₂ Variety.tens (image_congr fun _ _ => factor (N.beside i) _) (image_congr fun ψ _ => congrArg₂ (· * ·)
      (((N.f i).change_x _).trans ((congrArg _ (N.exp_inclusion ..)).trans (S.x i ψ).symm)) (factor (N.beside i) _))
  rw [lift, BlurredTotalSpace.res_lift, E.exp_eq v ψ same, E.exp_eq _ (γ.1 • ψ) (congrArg (γ.1 • ·) same)]

end FormsAsCovers.Summit.Far.Halves
