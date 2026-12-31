import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.ApproximateMultiples

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G Λ A B : Type} {V : Values} {S T : Set G} {l : List ℕ} {η δ : ℝ} {L : Layout G A B} {X Y : Ops G V} {y : FreeRing G}

def codim {P Q : Mod ℤ V} (f : P.M →ₗ[V.R] Q.M) : ℝ := Q.len - Q.dim f.range

section
variable {P Q W : Mod ℤ V} (f : P.M →ₗ[V.R] Q.M)

theorem codim_nonneg : 0 ≤ codim f := sub_nonneg.2 (Q.dim_le _)
theorem codim_eq : codim f = Q.len - P.len + P.dim f.ker := by rw [codim, ← Submodule.map_top, Mod.dim_map, top_inf_eq, Mod.dim_top]; ring

theorem dim_map_le (U) : Q.dim (Submodule.map f U) ≤ P.dim U := by linarith [Mod.dim_map f U, P.dim_nonneg (U ⊓ f.ker)]
theorem le_dim_map (U) : P.dim U ≤ Q.dim (Submodule.map f U) + P.dim f.ker := by linarith [Mod.dim_map f U, P.dim_mono (inf_le_right (a := U) (b := f.ker))]

theorem le_dim_comap (U : Submodule V.R Q.M) : Q.dim U ≤ Q.dim ((U.comap f).map f) + codim f := by
  rw [Submodule.map_comap_eq, codim]; linarith [Q.dim_sup f.range U, Q.dim_le (f.range ⊔ U)]

theorem codim_comp (g : Q.M →ₗ[V.R] W.M) : codim (g ∘ₗ f) ∈ Set.Icc (codim g) (codim g + codim f) := by
  refine ⟨sub_le_sub_left (W.dim_mono (LinearMap.range_comp_le_range ..)) _, ?_⟩
  rw [codim_eq g, codim, codim, LinearMap.range_comp]; linarith [le_dim_map g f.range]

theorem codim_onto (s : Surjective f) : codim f = 0 := by simp [codim, LinearMap.range_eq_top.2 s]

open CategoryTheory Limits RamanujanBound in
variable (P Q) in
theorem finite_prod : moduleLength V.R (P.M × Q.M) ≠ ⊤ :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (BigLength.finite V.R).ι
  ((BigLength.finite V.R).prop_of_iso ((BigLength.finite V.R).ι.mapBiprod P.toAct.X Q.toAct.X ≪≫ ModuleCat.biprodIsoProd ..) (P.toAct.X ⊞ Q.toAct.X).2).ne

end

namespace Ops

abbrev prod (X Y : Ops G V) : Ops G V := ⟨⟨X.M × Y.M, finite_prod X.space Y.space, Int.castRingHom _⟩, fun g => (X.op g).prodMap (Y.op g)⟩

def span (X : Ops G V) (U : Submodule V.R X.M) : Submodule V.R X.M := sInf {W | X.Stable W ∧ U ≤ W}

theorem stable_span (X : Ops G V) (U) : X.Stable (X.span U) := fun g v m => Submodule.mem_sInf.2 fun W k => k.1 g v (Submodule.mem_sInf.1 m W k)
theorem le_span {U} : U ≤ X.span U := le_sInf fun _ => And.right
theorem Stable.span_le {U W} (h : X.Stable W) (l : U ≤ W) : X.span U ≤ W := sInf_le ⟨h, l⟩

variable {U W : Submodule V.R X.M}

theorem Stable.dim_quot (h : X.Stable U) (W : Submodule V.R X.M) : h.quot.space.dim (W.map U.mkQ) = X.space.dim (W ⊔ U) - X.space.dim U := by
  rw [Mod.dim_map (A := X.space) (B := h.quot.space) U.mkQ, U.ker_mkQ, Mod.dim_sup]; ring

theorem Stable.len_quot (h : X.Stable U) : h.quot.space.len = X.space.len - X.space.dim U := by
  rw [← Mod.dim_top, ← U.range_mkQ, ← Submodule.map_top, h.dim_quot]; simp

theorem Stable.len_piece (k : X.Stable W) (h : X.Stable U) : (k.piece h).space.len = X.space.dim (W ⊔ U) - X.space.dim U := h.dim_quot W

theorem IsHom.quot {f W} (a : X.IsHom Y S f) (h : X.Stable U) (k : Y.Stable W) (l : U ≤ W.comap f) : h.quot.IsHom k.quot S (U.mapQ W f l) :=
  fun g m => U.mkQ_surjective.forall.2 fun v => congrArg W.mkQ (a g m v)

theorem IsHom.term_le {f U} (h : X.IsHom Y S f) (m : Made S U) : U X.tuple ≤ (U Y.tuple).comap f := by
  induction m with
  | bot => exact bot_le
  | top => exact le_rfl
  | sup _ _ a b => exact sup_le (a.trans (Submodule.comap_mono le_sup_left)) (b.trans (Submodule.comap_mono le_sup_right))
  | inf _ _ a b => exact inf_le_inf a b
  | map _ m a => rintro _ ⟨v, i, rfl⟩; exact ⟨_, a i, (h.act_of_mem m v).symm⟩
  | comap _ m a => exact fun v i => Set.mem_of_eq_of_mem (s := (_ : Submodule V.R Y.M).carrier) (h.act_of_mem m v).symm (a i)

theorem exists_term_le {U : Formula G} (m : Made S U) : ∃ C : NNReal, ∀ ⦃V η⦄ ⦃X Y : Ops G V⦄ ⦃f⦄, X.IsHom Y S f → X.space.dim f.ker ≤ η → codim f ≤ η →
    Y.space.dim (U Y.tuple) ≤ X.space.dim (U X.tuple) + C * η := by
  have easy {V η} {X Y : Ops G V} {f U} (h : X.IsHom Y S f) (l : X.space.dim f.ker ≤ η) (m : Made S U) : X.space.dim (U X.tuple) ≤ Y.space.dim (U Y.tuple) + η :=
    (le_dim_map f _).trans (add_le_add (Y.space.dim_mono (Submodule.map_le_iff_le_comap.2 (h.term_le m))) l)
  induction m with
  | bot => exact ⟨0, by simp⟩
  | top => exact ⟨1, fun _ _ X Y f _ _ c => by simp; linarith [codim_eq f, X.space.dim_nonneg f.ker]⟩
  | sup u u' p q =>
    refine ⟨p.choose + q.choose + 1, fun _ _ X Y f h k c => ?_⟩
    have := easy h k (u.inf u')
    simp only [Pi.sup_apply, Pi.inf_apply, Mod.dim_sup] at this ⊢
    push_cast; linarith [p.choose_spec h k c, q.choose_spec h k c]
  | inf u u' p q =>
    refine ⟨p.choose + q.choose + 1, fun _ _ X Y f h k c => ?_⟩
    have := easy h k (u.sup u')
    simp only [Pi.sup_apply, Pi.inf_apply, Mod.dim_sup] at this ⊢
    push_cast; linarith [p.choose_spec h k c, q.choose_spec h k c]
  | map u m p =>
    refine ⟨p.choose + 1, fun _ _ X Y f h k c => ?_⟩
    have := easy h k (u.inf (Made.bot.comap m))
    simp only [Pi.inf_apply, Formula.map, Formula.comap, Pi.bot_apply, Submodule.comap_bot, Mod.dim_map (A := X.space), Mod.dim_map (A := Y.space)] at this ⊢
    push_cast; linarith [p.choose_spec h k c]
  | @comap U a u m p =>
    refine ⟨p.choose + 2, fun _ _ X Y f h k c => ?_⟩
    have := easy h k ((Made.top.map m).sup u)
    have e {V} (X : Ops G V) := dim_inf_comap X.space (X.act a) ⊤ (U X.tuple)
    simp only [Pi.sup_apply, Formula.map, Formula.comap, Pi.top_apply, top_inf_eq, Mod.dim_top] at this e ⊢
    push_cast; linarith [p.choose_spec h k c, e X, e Y, codim_eq f, X.space.dim_nonneg f.ker]

end Ops

theorem Layout.Valid.prod (v : L.Valid X) (w : L.Valid Y) : L.Valid (X.prod Y) := fun m g n a =>
  LinearMap.ext fun x => Prod.ext congr($((v m g n a).eq) x.1) congr($((w m g n a).eq) x.2)

namespace Rule

variable (R : Rule A B) {K : ℝ} (bound : (R.C : ℝ) ^ l.length ≤ K) (v : L.Valid X) (w : L.Valid Y) {f : X.M →ₗ[V.R] Y.M} (hom : X.IsHom Y .univ f)
  {U U' : Submodule V.R X.M} {W W' : Submodule V.R Y.M}

section
include bound v

theorem gauge_le (y) (h : X.space.len ≤ η) : R.gauge L l y X ≤ K * η := (R.gauge_mem v l y).2.trans (mul_le_mul bound h X.space.len_nonneg (le_trans (by positivity) bound))

include w hom

theorem gauge_le_of_hom (y) (h : codim f ≤ η) : R.gauge L l y Y ≤ R.gauge L l y X + K * η := by
  have k : Y.Stable f.range := Submodule.map_top f ▸ Ops.Stable.top.map hom
  linarith [(R.gauge_exact v w (w.quot k) hom k.mkQ (LinearMap.exact_map_mkQ_range f) f.range.mkQ_surjective l y).2, R.gauge_le bound (w.quot k) y (k.len_quot.trans_le h)]

theorem gauge_quot (y) (a : X.Stable U) (b : Y.Stable W) (le : U ≤ W.comap f) (h : codim f ≤ η) (near : Y.space.dim W ≤ Y.space.dim (U.map f) + η) :
    R.gauge L l y b.quot - R.gauge L l y a.quot ∈ Set.Icc (R.gauge L l y Y - R.gauge L l y X - K * η) (K * η) := by
  refine ⟨?_, sub_le_iff_le_add'.2 (R.gauge_le_of_hom bound (v.quot a) (w.quot b) (hom.quot a b le) y ?_)⟩; swap
  · exact (codim_comp (P := X.space) (Q := a.quot.space) U.mkQ _).1.trans ((codim_comp (W := b.quot.space) f W.mkQ).2.trans (by rwa [codim_onto _ W.mkQ_surjective, zero_add]))
  have c := a.map hom
  have sub := Submodule.map_le_iff_le_comap.2 le
  have sum := R.gauge_split w (w.prod (v.quot a)) (v.quot a) (f := .inl V.R Y.M a.quot.M) (g := .snd V.R Y.M a.quot.M) (p := .fst V.R Y.M a.quot.M)
    (fun g _ _ => Prod.ext rfl (a.quot.op g).map_zero.symm) (fun _ _ _ => rfl) .inl_snd Prod.snd_surjective (fun _ _ _ => rfl) rfl l y
  let q : Y.M × (X.M ⧸ U) →ₗ[V.R] Y.M ⧸ U.map f := (U.map f).mkQ.coprod (-U.mapQ _ f (U.le_comap_map f))
  have app (x z) : q (x, U.mkQ z) = (U.map f).mkQ (x - f z) := by simp [q, sub_eq_add_neg]
  have ex : Exact (f.prod U.mkQ) q := Prod.forall.2 fun x => U.mkQ_surjective.forall.2 fun z => by
    rw [app, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨u, m, e⟩ => ⟨u + z, Prod.ext (by simp [e]) (by simpa using m)⟩,
      fun ⟨u, e⟩ => ⟨u - z, (Submodule.Quotient.eq U).1 (Prod.ext_iff.1 e).2, (map_sub ..).trans (congrArg (· - f z) (Prod.ext_iff.1 e).1)⟩⟩
  have push := (R.gauge_exact v (w.prod (v.quot a)) (w.quot c) (f := f.prod U.mkQ) (g := q) (fun g m x => Prod.ext (hom g m x) rfl)
    (fun g m => Prod.forall.2 fun x => U.mkQ_surjective.forall.2 fun z => (app (Y.op g x) (X.op g z)).trans <| .trans
      (congrArg (U.map f).mkQ (by rw [map_sub, hom g m] : _ = Y.op g (x - f z))) (congrArg (c.quot.op g) (app x z).symm)) ex
    ((U.map f).mkQ_surjective.forall.2 fun x => ⟨_, (app x 0).trans (by simp)⟩) l y).2
  have rest := (R.gauge_exact ((w.quot c).sub (b.map c.mkQ)) (w.quot c) (w.quot b) (b.map c.mkQ).subtype (Ops.IsHom.one.quot c b sub)
    (LinearMap.exact_iff.2 ((Submodule.ker_mapQ ..).trans (Submodule.range_subtype _).symm)) (Submodule.factor_surjective sub) l y).2
  linarith [R.gauge_le bound ((w.quot c).sub (b.map c.mkQ)) y (η := η) ((b.len_piece c).trans_le (by rw [sup_eq_left.2 sub]; linarith))]

theorem gauge_piece (y) (a : X.Stable U) (a' : X.Stable U') (b : Y.Stable W) (b' : Y.Stable W') (le : U ≤ W.comap f) (le' : U' ≤ W'.comap f)
    (near : Y.space.dim W ≤ Y.space.dim (U.map f) + η) : R.gauge L l y (b.piece b') ≤ R.gauge L l y (a.piece a') + K * η := by
  let g : (a.piece a').M →ₗ[V.R] (b.piece b').M := (U'.mapQ W' f le').restrict (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, le m, rfl⟩)
  let p : a.sub.M →ₗ[V.R] b.sub.M := f.restrict le
  refine R.gauge_le_of_hom bound ((v.quot a').sub _) ((w.quot b').sub _) (f := g) (fun c m x => Subtype.ext (hom.quot a' b' le' c m x)) y <|
    (codim_comp (P := a.sub.space) (Q := (a.piece a').space) (U'.mkQ.submoduleMap U) g).1.trans <| (codim_comp (W := (b.piece b').space) p (W'.mkQ.submoduleMap W)).2.trans ?_
  have := dim_map_le (P := b.sub.space) (Q := Y.space) W.subtype p.range
  rw [← LinearMap.range_comp, show W.subtype ∘ₗ p = f ∘ₗ U.subtype from rfl, LinearMap.range_comp, U.range_subtype] at this
  rw [codim_onto _ (W'.mkQ.submoduleMap_surjective W), codim, show b.sub.space.len = Y.space.dim W from rfl]
  linarith

end

variable (L l y η) in
structure SpanSandwich (c : ℝ) (P : Ops Λ V) (X : Ops G V) (ι : P.M →ₗ[V.R] X.M) : Prop where
  near ⦃U : Submodule V.R P.M⦄ : P.Stable U → X.space.dim (X.span (U.map ι)) ≤ X.space.dim (U.map ι) + η
  adds ⦃U U' : Submodule V.R P.M⦄ : P.Stable U → P.Stable U' → U' ≤ U → letI h := X.stable_span (U.map ι); letI k := X.stable_span (U'.map ι)
    R.gauge L l y (h.piece k) + R.gauge L l y h.quot ≤ R.gauge L l y k.quot + η
  len ⦃U : Submodule V.R P.M⦄ : P.Stable U → letI Q := (X.stable_span (U.map ι)).quot; |R.gauge L l 0 Q - c * Q.space.len| ≤ η

variable (L l S T η) in
structure Tracks (P : Ops Λ V) (X : Ops G V) (ι : P.M →ₗ[V.R] X.M) (Y : Ops G V) : Type 1 where
  Q : Ops G V
  g : P.M →ₗ[V.R] Q.M
  j : Q.M →ₗ[V.R] Y.M
  f : X.M →ₗ[V.R] Y.M
  comm : j ∘ₗ g = f ∘ₗ ι
  stable ⦃U : Formula G⦄ : Made S U → P.Stable ((U Q.tuple).comap g)
  early : Q.IsHom Y S j
  late : X.IsHom (Y.mask T) .univ f
  small : codim g ≤ η ∧ Q.space.dim j.ker ≤ η ∧ codim j ≤ η ∧ X.space.dim f.ker ≤ η
  len : R.type L l X (.image 1) ≤ R.type L l (Y.mask T) (.image 1) + η

omit R in
theorem exists_adds (K c : NNReal) (s : Finset {U : Formula G // Made S U}) : ∃ E : NNReal, ∀ ⦃Λ V L l T η y⦄ ⦃R : Rule A B⦄ ⦃P : Ops Λ V⦄ ⦃X Y : Ops G V⦄ ⦃ι⦄,
    (R.C : ℝ) ^ l.length ≤ K → L.Valid X → L.Valid Y → R.Tracks S T l η L P X ι Y → R.SpanSandwich l η L y c P X ι → Adds l (E * η) R L y (Y.mask T) (terms Y s) ∧
      ∀ W ∈ terms Y s, ∀ h : (Y.mask T).Stable W, |R.gauge L l 0 h.quot - c * h.quot.space.len| ≤ E * η := by
  choose C term using fun U : {U : Formula G // Made S U} => Ops.exists_term_le U.2
  let D := s.sup C + 2
  refine ⟨4 * K * D + 2 + c * (D + 1), fun Λ V L l T η y R P X Y ι bound v w t h => ?_⟩
  obtain ⟨g, j, j', f⟩ := t.small
  have z := (codim_nonneg _).trans g
  have two : 2 * η ≤ D * η := by gcongr; simp [D]
  have onto : codim t.f ≤ D * η := by linarith [(codim_comp ι t.f).1, t.comm ▸ (codim_comp t.g t.j).2]
  have near (W) (m : W ∈ terms Y s) (k : (Y.mask T).Stable W) : ∃ U, P.Stable U ∧ U.map ι ≤ W.comap t.f ∧ Y.space.dim W ≤ Y.space.dim ((U.map ι).map t.f) + D * η := by
    obtain ⟨U, m, rfl⟩ := m
    refine ⟨_, t.stable U.2, by rintro _ ⟨x, i, rfl⟩; exact (congrArg (· x ∈ U.1 Y.tuple) t.comm).mp (t.early.term_le U.2 i), ?_⟩
    rw [← Submodule.map_comp, ← t.comm, Submodule.map_comp]
    simp only [D, NNReal.coe_add, NNReal.coe_ofNat]
    linarith [term U t.early j j', le_dim_comap t.g (U.1 t.Q.tuple), le_dim_map t.j (((U.1 t.Q.tuple).comap t.g).map t.g),
      mul_le_mul_of_nonneg_right (NNReal.coe_mono (s.le_sup (f := C) m)) z]
  have wider {U U' : Submodule V.R P.M} (l : U ≤ U') : Y.space.dim ((U.map ι).map t.f) + D * η ≤ Y.space.dim ((X.span (U'.map ι)).map t.f) + D * η :=
    add_le_add_left (Y.space.dim_mono (Submodule.map_mono ((Submodule.map_mono l).trans Ops.le_span))) _
  have whole (y) : R.gauge L l y X ≤ R.gauge L l y (Y.mask T) + K * (D * η) + η := by
    have := (R.onto (l := l) v (w.mask T) (Set.subset_univ _) one_pos (by simpa using t.late.onto.weaken onto)).weaken (mul_le_mul_of_nonneg_right bound (by positivity))
    have len := t.len
    obtain ⟨⟨_, _, -, a⟩, _, _, -, b⟩ := And.intro (R.exists_word v l) (R.exists_word (w.mask T) l)
    simp only [gauge, ← a, ← b, one_smul] at this len ⊢
    linarith [this.rank_le (mem_polys y)]
  have pos : 0 ≤ K * (D * η) ∧ 0 ≤ c * (D * η) ∧ 0 ≤ c * η := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  push_cast
  refine ⟨fun W m W' m' k k' le => ?_, fun W m k => ?_⟩
  · obtain ⟨⟨U, a, b, d⟩, U', a', b', d'⟩ := And.intro (near W m k) (near W' m' k')
    replace b := (k.comap t.late).span_le (U := (U ⊔ U').map ι) (by rw [Submodule.map_sup]; exact sup_le b (b'.trans (Submodule.comap_mono le)))
    replace b' := (k'.comap t.late).span_le b'
    linarith [h.adds (a.sup a') a' le_sup_right, whole y, (R.gauge_quot bound v (w.mask T) t.late y (X.stable_span _) k b onto (d.trans (wider le_sup_left))).2,
      (R.gauge_quot bound v (w.mask T) t.late y (X.stable_span _) k' b' onto (d'.trans (wider le_rfl))).1,
      R.gauge_piece bound v (w.mask T) t.late y (X.stable_span _) (X.stable_span _) k k' b b' (d.trans (wider le_sup_left))]
  obtain ⟨U, a, b, d⟩ := near W m k
  replace b := (k.comap t.late).span_le b
  obtain ⟨lo, hi⟩ := R.gauge_quot bound v (w.mask T) t.late 0 (X.stable_span _) k b onto (d.trans (wider le_rfl))
  have len : |k.quot.space.len - (X.stable_span (U.map ι)).quot.space.len| ≤ D * η + η := by
    rw [k.len_quot, (X.stable_span _).len_quot, abs_le]
    constructor <;> linarith [codim_eq t.f, codim_nonneg t.f, d.trans (wider le_rfl), dim_map_le t.f (X.span (U.map ι)), le_dim_map t.f (X.span (U.map ι)),
      Y.space.dim_mono (Submodule.map_le_iff_le_comap.2 b)]
  have := abs_le.1 (h.len a)
  exact abs_le.2 ⟨by linarith [whole 0, mul_le_mul_of_nonneg_left (abs_le.1 len).2 c.coe_nonneg], by linarith [mul_le_mul_of_nonneg_left (abs_le.1 len).1 c.coe_nonneg]⟩

end Rule

end FormsAsCovers.Summit.Far.Words
