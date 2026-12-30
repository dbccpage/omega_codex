import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.AmbientExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Levels

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Function Pair
open GaussianFoundations.TestsBoundedBy (even)

variable {K Φ N G I Arr B : Type} [OpField K] [OpField Φ] [Consts K Φ] {V U : Values} [AddCommGroup N] [Module V.R N] {Λ : Degrees K Φ} {A : Subring Φ} {S Q : Set Site}
  {L : Layout G Arr B} {R : Rule Arr B} {η c : ℝ}

theorem Rule.gauge_le_of_ker {X Y Z : Ops G V} (v : L.Valid Y) (w : L.Valid Z) {p q} (a : X.IsHom Y .univ p) (b : X.IsHom Z .univ q) (s : Surjective p) (t : Surjective q)
    (le : p.ker ≤ q.ker) (l y) : R.gauge L l y Z ≤ R.gauge L l y Y := by
  obtain ⟨e, app⟩ : ∃ e : Y.M →ₗ[V.R] Z.M, ∀ x, e (p x) = q x := ⟨Submodule.liftQ _ _ le ∘ₗ (LinearMap.quotKerEquivOfSurjective _ s).symm.toLinearMap, by simp⟩
  simpa using R.gauge_le_of_hom (l := l) le_rfl v w (f := e) (fun g m => s.forall.2 fun x => by rw [← a g m, app, app, b g m]) y
    (codim_onto e (t.forall.2 fun x => ⟨_, app x⟩)).le

theorem Pair.length_image (P : Pair N V) {Z} (l : Z ≤ P.hi) (W) : length V (P.image Z) W = length V Z (P.preimage W) := by
  rw [image, Gauge.map_left, ← Gauge.map_eq _ P.hi.injective_subtype, Submodule.map_comap_subtype, inf_eq_right.2 l, preimage]

theorem Pair.le_preimage (P : Pair N V) (l : P.lo ≤ P.hi) (W) : P.lo ≤ P.preimage W := fun v m =>
  ⟨⟨v, l m⟩, (congrArg (· ∈ W) ((P.cls_eq_zero (v := ⟨v, l m⟩)).2 m)).mpr (zero_mem _), rfl⟩

theorem Pair.valid (P : Pair N V) {ω : G → Module.End V.R N} (h : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (ω g) (ω (L.arr m a))) : L.Valid (P.ops ω) :=
  fun m g n a => Pair.commute (h m g n a)

theorem Pair.act_eq {P : Pair N V} {f} (h : f ∈ P.ring) : P.act f = Pair.map h := dite_eq_left h

theorem Embed.Passes.square {F : Embed U (Pair.space (V := V) (N := N))} {P P' Q Q' S T f} (h : F.Passes P P' S) (k : F.Passes Q Q' T) (onto : length V P.hi (S.1 ⊔ P.lo) = 0)
    {d : (F.obj P).M →ₗ[U.R] P'.space.M} {e : (F.obj Q).M →ₗ[U.R] Q'.space.M} (p : ∀ x, d (F.map _ _ (incl h.le) x) = P'.cls ⟨_, h.hi x⟩)
    (q : ∀ x, e (F.map _ _ (incl k.le) x) = Q'.cls ⟨_, k.hi x⟩) (a : Takes P Q f) (b : Takes P' Q' (F.ext.hom f)) (l : ∀ v ∈ S.1, f v ∈ T.1) :
    ∀ x, e (F.map _ _ (Pair.map a) x) = Pair.map b (d x) := (F.incl_onto h.le onto).forall.2 fun x => by
  have t : Takes (of S) (of T) f := ⟨l, by simp⟩
  rw [p, F.comp_apply, show Pair.map a ∘ₗ incl h.le = incl k.le ∘ₗ Pair.map t from Pair.ext fun _ => rfl, ← F.comp_apply, q]
  exact congrArg Q'.cls (Subtype.ext ((F.exists_hom.choose_spec ..).trans (F.moved_eq t x)).symm)

variable (Λ A) in
def Acts (x : Φ) : Prop := x ∈ A ∨ (∃ c, x ∈ Λ.sec c) ∧ ∀ a ∈ A, Commute x a

namespace Lat

variable {P : Lat Λ} {Z : Submodule P.V.R P.N} {x : Φ}

theorem exists_keeps (h : Acts Λ A x) : ∃ c, ∀ ⦃Z Z'⦄, (∀ y ∈ Λ.sec c, ∀ v ∈ Z, P.φ y v ∈ Z') → times P.φ A Z ≤ (times P.φ A Z').comap (P.φ x) := by
  obtain m | ⟨⟨c, m⟩, comm⟩ := h
  · exact ⟨0, fun Z Z' k => times_le.2 fun a i v j => by simpa using mem_times (φ := P.φ) (L := A) (mul_mem m i) (k _ (Λ.const 0 1) v j)⟩
  · exact ⟨c, fun Z Z' k => times_le.2 fun a i v j => by
      rw [Submodule.mem_comap, ← Module.End.mul_apply, ((comm a i).map P.φ).eq]; exact mem_times (φ := P.φ) (L := A) i (k x m v j)⟩

theorem Between.keeps_times (z : P.Between Z) (h : Acts Λ A x) : times P.φ A Z ≤ (times P.φ A Z).comap (P.φ x) := (exists_keeps h).choose_spec fun _ => z.stable

theorem Between.keeps (z : P.Between Z) (h : Acts Λ A x) : P.span A Z ≤ (P.span A Z).comap (P.φ x) :=
  closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (z.keeps_times h)))

theorem Between.span_eq [Serves K Φ] (z : P.Between Z) (r : Λ.IsRing S A) (c : ¬(even ⁻¹' Q)ᶜ.Countable) (d : Disjoint S Q) :
    P.span A Z = (length P.V).closure (times P.φ {x ∈ A | Lies Qᶜ x} Z) := by
  refine le_antisymm ((Gauge.closure_mono _ (times_le.2 fun x m v i => ?_)).trans (Gauge.closed_closure ..).closure_eq.le) (Gauge.closure_mono _ (times_mono (fun _ => And.left) le_rfl))
  obtain ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ P.mono.directed_le).1 (z.hi i)
  exact Gauge.closure_mono _ (times_mono le_rfl inf_le_right) ((Gauge.le_closure_iff _).2
    (r.fresh_of_large c d Set.countable_empty (Set.empty_subset _) (z.isFull n) (P.span_ne r.tame inf_le_left)) (mem_times (φ := P.φ) (L := A) (Z := P.row n ⊓ Z) m ⟨k, i⟩))

variable (P) (t : Λ.IsTame A)

theorem mem_ring (h : Acts Λ A x) : P.φ x ∈ (P.pair t).ring := ⟨P.between_hi.keeps h, P.between_lo.keeps h⟩

abbrev ops (x : G → Φ) : Ops G P.V := (P.pair t).ops fun g => P.φ (x g)

abbrev base : Pair P.N P.V := ⟨P.hi, P.lo, ne_top_of_le_ne_top (P.finite 0) (show length _ P.hi P.lo ≤ _ by rw [P.length_hi le_rfl]; exact Gauge.anti_right _ bot_le)⟩

variable (R L η c) in
structure Flat (x : G → Φ) (l : List ℕ) (y : FreeRing G) : Prop where
  adds ⦃Z : Submodule P.V.R P.N⦄ (z : P.Between Z) : R.gauge L l y (z.sub.ops t x) + R.gauge L l y (z.quot.ops t x) ≤ R.gauge L l y (P.ops t x) + η
  len : |R.gauge L l 0 (P.ops t x) - c * (P.pair t).space.len| ≤ η

set_option maxHeartbeats 1600000 in
theorem alwaysSettles [Serves K Φ] (r : Λ.IsRing S A) {x : G → Φ} (acts : ∀ g, Acts Λ A (x g)) (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a)))
    (large : ¬(even ⁻¹' Q)ᶜ.Countable) (d : Disjoint S Q) (gen : ∀ a ∈ A, Lies Qᶜ a → ∃ g, x g = a) {b : I → Module.End P.V.R P.N} (all : ∀ c, ∀ y ∈ Λ.sec c, ∃ i, b i = P.φ y) {l y}
    (h : ∀ E : Ext P.N P.V, E.lat.Tight A η ∧ ∀ ⦃Z⦄ (z : E.lat.Between Z), ∀ y' ∈ ({0, y} : Set _), z.quot.Flat L R η c r.tame x l y') :
    R.SettlesInEveryEmbedding L l y η c ((P.pair isRing_bot.tame).ops b) (P.ops r.tame x) (incl (P.pair_mono _ _ bot_le)) := by
  refine ⟨Pair P.N P.V, Pair.space, fun U F₁ y' mem => ?_⟩
  let F : Embed U (Pair.space (V := P.V) (N := P.N)) := ⟨(F₁.obj <| .inr ·), fun i j => F₁.map (.inr i) (.inr j), (F₁.map_id <| .inr ·),
    F₁.map_comp (i := .inr _) (j := .inr _) (k := .inr _), F₁.exact (i := .inr _) (j := .inr _) (k := .inr _), F₁.rank (i := .inr _) (j := .inr _), (F₁.like <| .inr ·),
    F₁.onto (i := .inr _) (j := .inr _)⟩
  obtain ⟨tight, flat⟩ := h F.ext
  clear h
  set E := F.ext.lat
  have t := r.tame
  have valid (P : Lat Λ) (Q : Pair P.N P.V) : L.Valid (Q.ops fun g => P.φ (x g)) := Q.valid fun m g n a => (comm m g n a).map P.φ
  let Q₁ : Pair P.N P.V := ⟨times P.φ A P.hi, P.span A P.lo, ne_top_of_le_ne_top (P.pair t).finite ((length P.V).mono_left (Gauge.le_closure ..))⟩
  let T (n) : {T : Submodule P.V.R P.N // Small T} := ⟨times P.φ A (P.row n), .mono (P.span_ne t le_rfl) (Gauge.le_closure ..)⟩
  have first (n) : F.Passes P.base E.base ⟨P.row n, P.finite n⟩ := ⟨⟨P.row_le n, bot_le⟩, fun v => E.row_le n ((F.sub_eq (P.finite n)).ge ⟨v, rfl⟩),
    le_iSup (fun n => F.sub (P.row n ⊓ P.lo)) n⟩
  have second (n) : F.Passes Q₁ (E.pair t) (T n) := ⟨⟨times_mono le_rfl (P.row_le n), bot_le⟩, fun v => (Gauge.closed_closure ..) (X := F.sub (T n))
    (F.ext.big_hi ▸ (F.ext.length_span (T n).2 P.between_hi A).trans (Gauge.eq_zero _ ((times_mono le_rfl (P.row_le n)).trans (Gauge.le_closure ..)))) ((F.sub_eq (T n).2).ge ⟨v, rfl⟩),
    Gauge.closed_closure _ _ ((F.ext.length_span ((T n).2.mono inf_le_left) P.between_lo A).trans (Gauge.eq_zero _ inf_le_right))⟩
  have spans (P : Lat Λ) : length _ (times P.φ A P.hi) (times P.φ A (P.row 0) ⊔ P.span A P.lo) = 0 := (Gauge.le_closure_iff _).1 <|
    (Gauge.le_closure ..).trans <| (P.span_hi A).trans_le <| Gauge.closure_mono _ (by rw [times_sup]; exact sup_le_sup_left (Gauge.le_closure ..) _)
  obtain ⟨⟨e₀, p₀⟩, e, p⟩ := And.intro ((first 0).exists_map P.hi_null) ((second 0).exists_map (spans P))
  replace p₀ (n) := p₀ ⟨_, P.finite n⟩ (P.mono n.zero_le) (first n)
  replace p (n) := p (T n) (times_mono le_rfl (P.mono n.zero_le)) (second n)
  let Y := F.ops Q₁ (Q₁.ops fun g => P.φ (x g)).op
  let X := F₁.ops (.inl true) (P.ops t x).op
  have l₀ : P.base ≤ P.pair isRing_bot.tame := ⟨le_word, le_word⟩
  have l₁ : Q₁ ≤ P.pair t := ⟨Gauge.le_closure .., le_rfl⟩
  have l₂ : P.base ≤ Q₁ := ⟨le_times A.one_mem, le_word⟩
  have l₃ : E.base ≤ E.pair t := ⟨le_word, le_word⟩
  let g : (F.obj P.base).M →ₗ[U.R] _ := F₁.map (.inr P.base) (.inl false) (incl l₀)
  let f : Y.M →ₗ[U.R] X.M := F₁.map (.inr Q₁) (.inl true) (incl l₁)
  let j := F.map _ _ (incl l₂)
  set ι := F₁.map (.inl false) (.inl true) (incl (P.pair_mono isRing_bot.tame t bot_le))
  have fj : f ∘ₗ j = ι ∘ₗ g := (F₁.map_comp (i := .inr P.base) (j := .inr Q₁) (k := .inl true) ..).symm.trans <|
    .trans (congrArg _ (Pair.ext fun _ => by rfl)) (F₁.map_comp (i := .inr P.base) (j := .inl false) (k := .inl true) ..)
  have null {Q Q' : Pair P.N P.V} (l : Q ≤ Q') (a : Q'.hi = (length _).closure Q.hi) (b : ∀ X, length _ X Q'.lo = length _ X Q.lo) : Null (incl l) :=
    ⟨by rw [codim_incl, a, Gauge.real, Gauge.closure_left, Gauge.eq_zero _ le_sup_left]; rfl, by simp [len_eq, Gauge.real, a, b]⟩
  have bot (Z) : times P.φ (⊥ : Subring Φ) Z = Z := (times_le.2 fun _ m => bot_le (a := subspaceStabilizer₂ P.φ Z) m).antisymm (le_times (one_mem _))
  have ng : Null g := Null.embed F₁ (i := .inr P.base) (j := .inl false) (null l₀ (congrArg (length P.V).closure (bot P.hi)) fun X => (Gauge.closure_right ..).trans (congrArg (length P.V X) (bot P.lo)))
  have nf : Null f := Null.embed F₁ (i := .inr Q₁) (j := .inl true) (null l₁ rfl fun _ => rfl)
  have ne : Null e := by
    have le : F.sub (T 0) ≤ (E.pair t).hi := (F.sub_eq (T 0).2).trans_le (Set.range_subset_iff.2 (second 0).hi)
    have len (P : Lat Λ) : (P.pair t).space.len ≤ (length _).real (times P.φ A (P.row 0)) (P.span A P.lo) := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (P.span_ne t le_rfl) (Gauge.mono _ (Gauge.le_closure ..) bot_le)) ((Gauge.closure_left (length P.V) ..).trans_le ((Gauge.triangle _ _ _ (P.span A P.lo)).trans_eq ((congrArg₂ (· + ·) (spans P) (Gauge.sup_self ..)).trans (zero_add _))))
    have big : (E.pair t).space.len ≤ (E.pair t).space.dim ((E.pair t).image (F.sub (T 0))) := (len E).trans <| ((E.pair t).dim_image le).ge.trans' <|
      ENNReal.toReal_mono (ne_top_of_le_ne_top (E.pair t).finite ((length E.V).mono_left le)) <| Gauge.mono_left _ <|
        times_le.2 fun a m _ => F.ext.mem (P.finite 0) (T 0).2 fun _ => mem_times (φ := P.φ) m
    refine ⟨sub_nonpos.2 (big.trans (Mod.dim_mono _ ?_)), le_trans ?_ (Mod.dim_le _ ((E.pair t).image (F.sub (T 0))))⟩
    · rintro _ ⟨⟨v, _⟩, m, rfl⟩
      obtain ⟨v, rfl⟩ := (F.sub_eq (T 0).2).le m
      exact ⟨_, p 0 v⟩
    rw [(E.pair t).dim_image le, (F.like Q₁ Empty.elim).len, one_mul]
    exact ((null l₁ rfl fun _ => rfl).len.trans (len P)).trans (congrArg ENNReal.toReal (F.ext.length_span (T 0).2 P.between_lo A)).ge
  have keeps (g) : P.φ (x g) ∈ Q₁.ring := ⟨P.between_hi.keeps_times (acts g), P.between_lo.keeps (acts g)⟩
  have hf : Y.IsHom X .univ f := fun g _ => LinearMap.congr_fun <| (F₁.map_comp (i := .inr Q₁) (j := .inr Q₁) (k := .inl true) ..).symm.trans <|
    .trans (congrArg _ (LinearMap.ext (f := incl l₁ ∘ₗ Q₁.act (P.φ (x g))) (g := (P.ops t x).op g ∘ₗ incl l₁) (incl_act l₁ (keeps g) (P.mem_ring t (acts g)))))
      (F₁.map_comp (i := .inr Q₁) (j := .inl true) (k := .inl true) (incl l₁) ((P.ops t x).op g))
  have he : Y.IsHom (E.ops t x) .univ e := fun g _ => by
    obtain ⟨c, k⟩ := P.exists_keeps (acts g)
    simpa only [Y, Pair.act_eq (keeps g), Pair.act_eq (E.mem_ring t (acts g))] using
      (second 0).square (second (0 + c)) (spans P) (p _) (p _) (keeps g) (E.mem_ring t (acts g)) (k fun _ m _ => P.keeps m)
  have ej : e ∘ₗ j = incl l₃ ∘ₗ e₀ := LinearMap.ext <| (F.incl_onto (first 0).le P.hi_null).forall.2 fun v =>
    have l : ⟨_, P.finite 0⟩ ≤ T 0 := le_times A.one_mem
    (congrArg e ((F.incl_incl ..).trans (F.incl_incl (P := of ⟨_, P.finite 0⟩) (Q := of (T 0)) ⟨l, le_rfl⟩ (second 0).le v).symm)).trans <| (p 0 _).trans <|
      .trans (by exact congrArg (E.pair t).cls (Subtype.ext (F.into_step l v))) (congrArg (incl l₃) (p₀ 0 v).symm)
  let Z (W : Submodule U.R (F₁.obj (.inl false)).M) := E.base.preimage ((W.comap g).map e₀)
  have key {W} (w : (F₁.ops (.inl false) ((P.pair isRing_bot.tame).ops b).op).Stable W) : ∃ _ : E.Between (Z W), letI W₀ := Y.span ((W.comap g).map j)
      letI W₂ := (E.pair t).image (E.span A (Z W))
      (E.ops t x).Stable W₂ ∧ W₀ ≤ (X.span (W.map ι)).comap f ∧ X.space.dim (X.span (W.map ι)) = Y.space.dim W₀ ∧ W₀ ≤ W₂.comap e ∧
        (E.pair t).space.dim W₂ = Y.space.dim W₀ ∧ Y.space.dim W₀ ≤ X.space.dim (W.map ι) + η := by
    have z : E.Between (Z W) := by
      refine ⟨E.base.le_preimage E.le _, Submodule.map_subtype_le .., ?_⟩
      rintro c a m _ ⟨v, ⟨u, i, eq⟩, rfl⟩
      obtain ⟨k, same⟩ := all c a m
      have ring (P : Lat Λ) : P.φ a ∈ P.base.ring := ⟨P.between_hi.stable m, P.stable m⟩
      refine ⟨⟨_, (ring E).1 v v.2⟩, ⟨_, ?_, ((first 0).square (first (0 + c)) P.hi_null (p₀ _) (p₀ _) (ring P) (ring E) (fun _ => P.keeps m) u).trans (congrArg _ eq)⟩, rfl⟩
      refine Set.mem_of_eq_of_mem (s := W) (LinearMap.congr_fun ((F₁.map_comp (i := .inr P.base) (j := .inr P.base) (k := .inl false) ..).symm.trans <|
        .trans (congrArg _ ?_) (F₁.map_comp (i := .inr P.base) (j := .inl false) (k := .inl false) (incl l₀) ((P.pair isRing_bot.tame).act (b k)))) u) (w k _ i)
      rw [same, ← Pair.act_eq (ring P)]
      exact LinearMap.ext (incl_act l₀ (ring P) (P.mem_ring _ (.inr ⟨⟨c, m⟩, fun _ i => let ⟨n, e⟩ := Subring.mem_bot.1 i; e ▸ Int.commute_cast a n⟩)))
    have le : E.span A (Z W) ≤ (E.pair t).hi := word_mono le_rfl z.hi
    have stable : (E.ops t x).Stable ((E.pair t).image (E.span A (Z W))) := by
      rintro g _ ⟨v, m, rfl⟩; exact ⟨⟨_, _⟩, z.keeps (acts g) m, (act_cls (E.mem_ring t (acts g)) v).symm⟩
    have image : ((W.comap g).map j).map e = (E.pair t).image (Z W) := by rw [← Submodule.map_comp, ej, Submodule.map_comp, ← map_image l₃ z.hi, image_preimage]
    have other : ((W.comap g).map j).map f = ((W.comap g).map g).map ι := by rw [← Submodule.map_comp, fj, Submodule.map_comp]
    have same {X : Ops G U} {f W₁} (hom : Y.IsHom X .univ f) (n : Null f) (s : X.Stable W₁) (l : ((W.comap g).map j).map f ≤ W₁)
        (z : length U W₁ ((Y.span ((W.comap g).map j)).map f) = 0) : Y.span ((W.comap g).map j) ≤ W₁.comap f ∧ X.space.dim W₁ = Y.space.dim (Y.span ((W.comap g).map j)) :=
      have l := (s.comap hom).span_le (Submodule.map_le_iff_le_comap.1 l)
      ⟨l, (((X.space.dim_mono le_sup_left).trans (length_eq_zero.1 z)).antisymm (X.space.dim_mono (Submodule.map_le_iff_le_comap.2 l))).trans (n.dim_map _)⟩
    have a := same hf nf (X.stable_span (W.map ι)) (other.trans_le ((Submodule.map_mono (W.map_comap_le g)).trans (Ops.le_span (X := X)))) <| (Gauge.le_closure_iff _).1 <|
      ((Y.stable_span _).map hf).closure.span_le <| (Gauge.le_closure_iff _).2 <| nonpos_iff_eq_zero.1 <|
        ((Gauge.anti_right _ (other.ge.trans (Submodule.map_mono Ops.le_span))).trans (Gauge.map_le ..)).trans
          (length_eq_zero.2 (by rw [sup_eq_left.2 (W.map_comap_le g), ng.dim_map, ng.dim_comap])).le
    have b := same he ne stable (image.trans_le (Submodule.map_mono (Submodule.comap_mono le_word))) <| ((E.pair t).length_image le _).trans <| by
      rw [z.span_eq r large d, Gauge.closure_left]
      refine Gauge.eq_zero _ (times_le.2 fun a m v i => ?_)
      obtain ⟨g, rfl⟩ := gen a m.1 m.2
      have := (Y.stable_span _).map he g _ (Submodule.map_mono Ops.le_span (image.ge ⟨⟨v, le (le_word i)⟩, i, rfl⟩))
      exact ⟨_, (congrArg (· ∈ (Y.span ((W.comap _).map j)).map e) (act_cls (E.mem_ring t (acts g)) ⟨v, le (le_word i)⟩)).mp this, rfl⟩
    refine ⟨z, stable, a.1, a.2, b.1, b.2, ?_⟩
    grw [← b.2, ← X.space.dim_mono (other.trans_le (Submodule.map_mono (W.map_comap_le g))), nf.dim_map, ← ne.dim_map, image, (E.pair t).dim_image le,
      (E.pair t).dim_image (le_word.trans le), ← ENNReal.toReal_ofReal tight.nonneg]
    refine ENNReal.toReal_le_add ?_ (ne_top_of_le_ne_top (E.pair t).finite ((length E.V).mono_left (le_word.trans le))) ENNReal.ofReal_ne_top
    exact (Gauge.mono_left _ (le_sup_right (a := Z W))).trans ((Gauge.sup_left ..).trans_le (add_le_add le_rfl (tight.coker z)))
  have vX : L.Valid X := (valid P (P.pair t)).like (F₁.like (.inl true) (P.ops t x).op)
  have congr {X Y : Ops G U} (v : L.Valid X) (w : L.Valid Y) (e : X.type = Y.type) (y) : R.gauge L l y X = R.gauge L l y Y := by
    simpa using R.gauge_congr v w one_pos (by simpa using e) l y
  have hom {Q Q' : Pair E.N E.V} (l : Q ≤ Q') (a : ∀ g, E.φ (x g) ∈ Q.ring) (b : ∀ g, E.φ (x g) ∈ Q'.ring) :
    (Q.ops fun g => E.φ (x g)).IsHom (Q'.ops fun g => E.φ (x g)) .univ (incl l) := fun g _ => incl_act l (a g) (b g)
  have ring (P : Lat Λ) (g) := P.mem_ring t (acts g)
  have quot {Z} (z : E.Between Z) (s : (E.ops t x).Stable ((E.pair t).image (E.span A Z))) : s.quot.type = (z.quot.ops t x).type := by
    have l : E.pair t ≤ z.quot.pair t := ⟨le_rfl, word_mono le_rfl z.lo⟩
    have k : (incl l).ker = (E.pair t).image (E.span A Z) := (Submodule.map_comap_eq_of_surjective (cls_surjective _) _).symm.trans
      (congrArg _ (Submodule.ext fun v => (z.quot.pair t).cls_eq_zero))
    let q : s.quot.M →ₗ[U.R] (z.quot.pair t).space.M := Submodule.liftQ _ _ k.ge
    have o := codim_onto q (.of_comp (g := Submodule.mkQ _) (incl_surjective l le_sup_left))
    refine Ops.IsHom.type_eq (f := q) (fun g m => (Submodule.mkQ_surjective _).forall.2 (hom l (ring E) (ring z.quot) g m)) ⟨o.le, ?_⟩
    linarith [codim_eq q, (congrArg s.quot.space.dim (Submodule.ker_liftQ_eq_bot _ _ k.ge k.le : q.ker = ⊥)).trans s.quot.space.dim_bot]
  have eq {W} (w : (F₁.ops (.inl false) ((P.pair isRing_bot.tame).ops b).op).Stable W) : (X.stable_span (W.map ι)).quot.type = ((key w).1.quot.ops t x).type := by
    obtain ⟨z, s, a, b, c, d, -⟩ := key w
    exact (hf.type_quot nf (Y.stable_span _) _ a b).symm.trans ((he.type_quot ne _ s c d).trans (quot z s))
  refine ⟨fun W w => let ⟨_, _, _, a, _, _, b⟩ := key w; a.trans_le b, fun W W' w w' le => ?_, fun W w => ?_⟩; swap
  · have := congrFun (eq w) (.image 1)
    rw [Ops.type_one, Ops.type_one] at this
    exact (congrArg₂ (|· - c * ·|) (congr (vX.quot _) (valid (key w).1.quot _) (eq w) 0) this).trans_le (flat (key w).1 y' mem).len
  obtain ⟨⟨z, s, a, b, c, d, -⟩, z', s', a', b', c', d', -⟩ := And.intro (key w) (key w')
  have sub : Z W' ≤ Z W := Submodule.map_mono (Submodule.comap_mono (Submodule.map_mono (Submodule.comap_mono le)))
  have flag : z'.quot.Between (Z W) := ⟨sub, z.hi, z.stable⟩
  have mono {X : Ops G U} {W W'} (l : W' ≤ W) : X.span W' ≤ X.span W := (X.stable_span _).span_le (l.trans Ops.le_span)
  have low := mono (X := Y) (Submodule.map_mono (f := j) (Submodule.comap_mono (f := g) le))
  have piece := (hf.type_piece nf (Y.stable_span _) (X.stable_span _) a b (Y.stable_span _) (X.stable_span _) a' b' low (mono (Submodule.map_mono le))).symm.trans
    (he.type_piece ne _ s c d _ s' c' d' low (Submodule.map_mono (Submodule.comap_mono (word_mono le_rfl sub))))
  have v := ((valid E (E.pair t)).quot s').sub (s.map s'.mkQ)
  suffices R.gauge L l y' (s.piece s') ≤ R.gauge L l y' (flag.sub.ops t x) by
    linarith [congr ((vX.quot _).sub _) v piece y', congr (vX.quot _) (valid z.quot _) (eq w) y', congr (vX.quot _) (valid z'.quot _) (eq w') y', (flat z' y' mem).adds flag,
      show R.gauge L l y' (flag.quot.ops t x) = R.gauge L l y' (z.quot.ops t x) from rfl]
  let M : Pair E.N E.V := ⟨E.span A (Z W), E.span A E.lo, ne_top_of_le_ne_top (E.pair t).finite ((length E.V).mono_left (word_mono le_rfl z.hi))⟩
  have m (g) : E.φ (x g) ∈ M.ring := ⟨z.keeps (acts g), E.between_lo.keeps (acts g)⟩
  have l₄ : M ≤ flag.sub.pair t := ⟨word_mono le_rfl z.iSup_eq.ge, word_mono le_rfl z'.lo⟩
  have l₅ : M ≤ E.pair t := ⟨word_mono le_rfl z.hi, le_rfl⟩
  let q : M.space.M →ₗ[U.R] (s.piece s').M := (((E.pair t).image (E.span A (Z W'))).mkQ ∘ₗ incl l₅).codRestrict (((E.pair t).image (E.span A (Z W))).map (Submodule.mkQ _))
    (M.cls_surjective.forall.2 fun v => ⟨_, ⟨⟨v, l₅.1 v.2⟩, v.2, rfl⟩, rfl⟩)
  refine R.gauge_le_of_ker (valid flag.sub _) v (hom l₄ m (ring flag.sub)) (q := q)
    (fun g i v => Subtype.ext (s'.mkQ.comp (hom l₅ m (ring E)) g i v)) (incl_surjective l₄ (le_sup_of_le_left (word_mono le_rfl z.iSup_eq.le))) ?_
    (M.cls_surjective.forall.2 fun v i => Subtype.ext ((Submodule.Quotient.mk_eq_zero ((E.pair t).image (E.span A (Z W')))).2
      ⟨⟨v, l₅.1 v.2⟩, (flag.sub.pair t).cls_eq_zero.1 i, rfl⟩)) l y'
  rintro ⟨_, _, ⟨v, i, rfl⟩, rfl⟩; exact ⟨M.cls ⟨v, i⟩, rfl⟩

end Lat

end FormsAsCovers.Summit.Far.Words
