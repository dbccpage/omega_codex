import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.NullWordsStandard
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeWordLimit

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Pair Filter Topology Letters Classical
open GaussianFoundations.TestsBoundedBy (even)

variable {K Φ Arr G B J I E α : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} {c C : NNReal} {Λ : Degrees K Φ} {A : Subring Φ} {x : Φ} {n : ℕ}

theorem Lat.abs_act_le (P : Lat Λ) (t : Λ.IsTame A) (mem : P.φ x ∈ (P.pair t).ring) (le : (P.row 0).map (P.φ x) ≤ P.span A (P.row n))
    (ne : length P.V (P.hi ⊓ P.span A P.lo) P.lo ≠ ⊤) : letI W := P.pair t
    |W.space.dim (W.act (P.φ x)).range - ‖x‖ * W.space.len| ≤ 4 * ((length P.V).real (P.span A (P.row n)) (P.row 0) + (length P.V).real (P.hi ⊓ P.span A P.lo) P.lo) := by
  let W := P.pair t; let Y := P.span A (P.row n); let G := length P.V
  have fin {U} (l : U ≤ Y) (Z) : G U Z ≠ ⊤ := ne_top_of_le_ne_top (P.span_ne t le_rfl) (G.mono l bot_le)
  have inside : P.row 0 ≤ Y := (P.mono n.zero_le).trans le_word
  have top : Y ≤ W.hi := word_mono le_rfl (P.row_le n)
  have meet (U Z T : Submodule P.V.R P.N) : G (U ⊓ T) (Z ⊓ T) ≤ G U Z :=
    (G.anti_right (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans ((Gauge.self_inf ..).trans_le (G.mono_left inf_le_left))
  have small : G.real (Y ⊓ W.lo) (P.row 0 ⊓ P.lo) ≤ G.real Y (P.row 0) + G.real (P.hi ⊓ P.span A P.lo) P.lo := ENNReal.toReal_le_add ((G.triangle _ _ _).trans <|
    add_le_add (meet ..) ((G.mono (le_inf (inf_le_inf_right _ (P.row_le 0)) inf_le_left) (inf_comm ..).le).trans (meet ..))) (fin le_rfl _) ne
  have key (x) (mem : P.φ x ∈ W.ring) (le : (P.row 0).map (P.φ x) ≤ Y) : |W.space.dim (W.image ((P.row 0).map (P.φ x))) - ‖x‖ * (G.real (P.row 0) ⊥ - G.real (P.row 0 ⊓ P.lo) ⊥)| ≤
      G.real Y (P.row 0) + G.real (P.hi ⊓ P.span A P.lo) P.lo := by
    obtain ⟨_, _⟩ := IsFull.between (G := G) (inf_eq_left.2 (P.row_le 0) ▸ P.between_hi.isFull 0) (P.finite 0) inside (fin le_rfl _) le_rfl (le_inf le LinearMap.map_le_range)
    obtain ⟨_, _⟩ := (P.between_lo.isFull 0).between (G := G) (x := x) (Y := Y ⊓ W.lo) (U := (P.row 0).map (P.φ x) ⊓ W.lo) (fin (inf_le_left.trans inside) _) (inf_le_inf inside le_word)
      (fin inf_le_left _) (by rintro _ ⟨v, m, rfl⟩; exact ⟨⟨v, m.1, rfl⟩, mem.2 v (le_word m.2)⟩) (le_inf (inf_le_inf_right _ le) (inf_le_left.trans LinearMap.map_le_range))
    have sum : G.real _ _ + G.real _ ⊥ = G.real _ ⊥ := (ENNReal.toReal_add (fin le _) (fin (inf_le_left.trans le) _)).symm.trans (congrArg _ (G.add_of_le (inf_le_left (b := W.lo)) bot_le))
    rw [Gauge.real, Gauge.self_inf, ← Gauge.real] at sum
    rw [W.dim_image (le.trans top), abs_le]
    constructor <;> linarith [show 0 ≤ G.real (P.hi ⊓ P.span A P.lo) P.lo from ENNReal.toReal_nonneg]
  have one := key 1 (by simp) (by simpa [Module.End.one_eq_id])
  simp only [map_one, Module.End.one_eq_id, Submodule.map_id, norm_one, one_mul] at one
  have all : W.space.len ≤ G.real Y (P.row 0) + W.space.dim (W.image (P.row 0)) := (W.dim_image (inside.trans top)).symm ▸ ENNReal.toReal_le_add
    ((G.triangle _ (P.span A (P.row 0) ⊔ W.lo) _).trans (by
      erw [show W.hi = _ from P.span_hi A, P.span_sup, zero_add, Gauge.sup_self]
      exact (G.mono_left (word_mono le_rfl (P.mono n.zero_le))).trans (G.triangle ..))) (fin le_rfl _) (fin inside _)
  have image : (W.image (P.row 0)).map (W.act (P.φ x)) = W.image ((P.row 0).map (P.φ x)) := le_antisymm
    (by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨⟨_, mem.1 v v.2⟩, ⟨v, m, rfl⟩, (act_cls mem v).symm⟩)
    (by rintro _ ⟨⟨_, _⟩, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨v, top (inside m)⟩, m, rfl⟩, act_cls mem _⟩)
  obtain ⟨⟨_, _⟩, p, q⟩ := And.intro (abs_le.1 (image ▸ key x mem le)) (abs_le.1 one)
  have a := Mod.dim_map (W.act (P.φ x)) ⊤
  rw [Submodule.map_top, Mod.dim_top] at a
  have z : 0 ≤ G.real Y (P.row 0) ∧ 0 ≤ G.real (P.hi ⊓ P.span A P.lo) P.lo := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  have size : |‖x‖ * (W.space.len - (G.real (P.row 0) ⊥ - G.real (P.row 0 ⊓ P.lo) ⊥))| ≤ 2 * (G.real Y (P.row 0) + G.real (P.hi ⊓ P.span A P.lo) P.lo) := by
    rw [abs_mul, abs_norm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by simpa using rank_mul_le_right x 1)).trans (abs_le.2 ⟨by linarith [W.space.dim_le (W.image (P.row 0))], by linarith⟩)
  rw [abs_le] at size ⊢
  constructor <;> linarith [Mod.dim_map (W.act (P.φ x)) (W.image (P.row 0)), W.space.dim_mono (inf_le_inf_right (W.act (P.φ x)).ker (le_top (a := W.image (P.row 0)))),
    W.space.dim_mono (LinearMap.map_le_range (f := W.act (P.φ x)) (p := W.image (P.row 0)))]

theorem Lat.IsDeep.tendsto_act {ι : Type*} {l : Filter ι} {P : ι → Lat Λ} {𝓐} (h : IsDeep l P 𝓐) (mem : A ∈ 𝓐) (m : x ∈ Subring.closure {x | Acts Λ A x}) :
    Tendsto (fun i => letI W := (P i).pair (h.tame A mem); W.space.dim (W.act ((P i).φ x)).range - ‖x‖ * W.space.len) l (𝓝 0) := by
  have t := h.tame A mem
  obtain ⟨c, keeps⟩ : ∃ c, ∀ (P : Lat Λ) n, times P.φ A (P.row n) ≤ (times P.φ A (P.row (n + c))).comap (P.φ x) := by
    induction m using Subring.closure_induction with
    | mem x m =>
      obtain m | ⟨⟨c, m⟩, comm⟩ := m
      · exact ⟨0, fun P n => times_le.2 fun a i v k => by simpa using mem_times (φ := P.φ) (mul_mem m i) k⟩
      · exact ⟨c, fun P n => times_le.2 fun a i v k => by
          rw [Submodule.mem_comap, ← Module.End.mul_apply, ((comm a i).map P.φ).eq]; exact mem_times i (P.keeps m k)⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, fun _ _ _ => by simp⟩
    | neg _ _ h => exact h.imp fun _ h P n _ m => by simpa using h P n m
    | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨a + b, fun P n _ m => by
        simpa using add_mem (times_mono le_rfl (P.mono (b := n + (a + b)) (by omega)) (p P n m)) (times_mono le_rfl (P.mono (by omega)) (q P n m))⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨b + a, fun P n _ m => by simpa [add_assoc] using p P _ (q P n m)⟩
  obtain ⟨M, bound⟩ := h.bounded
  have deep : Λ.IsDeep l (fun i => length (P i).V) (P · |>.φ) (P · |>.row c) := ⟨fun i => by simpa only [inf_eq_left.2 ((P i).row_le c)] using (P i).between_hi.isFull c,
    ⟨1 + M, (bound.and ((h.narrow c).eventually_le_const one_pos)).mono fun _ k => (Gauge.triangle ..).trans (add_le_add k.2 k.1)⟩,
    fun k => squeeze (h.narrow (c + k)) fun i => Gauge.mono _ (times_le.2 fun _ m _ => (P i).keeps m) ((P i).mono c.zero_le)⟩
  have first := squeeze (by simpa using (deep.tendsto t).add (h.narrow c)) fun i => (length (P i).V).triangle ((P i).span A ((P i).row c)) ((P i).row c) ((P i).row 0)
  have real := ENNReal.tendsto_toReal ENNReal.zero_ne_top
  refine squeeze_zero_norm' (((h.pure A mem).eventually_ne ENNReal.zero_ne_top).mono fun i => (P i).abs_act_le t 
    (Subring.closure_le (t := .comap (P i).φ ((P i).pair t).ring) |>.2 (fun _ => (P i).mem_ring t) m)
    (Submodule.map_le_iff_le_comap.2 (((le_times A.one_mem).trans (zero_add c ▸ keeps (P i) 0)).trans (Submodule.comap_mono (Gauge.le_closure ..))))) ?_
  simpa using! ((real.comp first).add (real.comp (h.pure A mem))).const_mul 4

variable {L : Layout G Arr B} in
theorem Setup.eventually_drops {σ : Setup Λ L} {R : Rule Arr B} {𝓕 S η} (ring : Λ.IsRing S σ.frame) (b : R.Bounded C) (closed : Lat.Closed 𝓕)
    (simple : ∀ᶠ P in 𝓕, σ.Simple R η c C n P ∧ ∀ ⦃Z⦄ (z : P.Between Z), σ.Simple R η c C n z.sub) :
    ∀ᶠ P in 𝓕, ∀ ⦃w⦄ (h : σ.Wild P w), h.cube.Fits n ((3 + 4 * c + 4 * C) * η) c C R ∧ h.cube.Drops R n ((3 + 4 * c + 4 * C) * η) c C := by
  filter_upwards [simple, (finite_Iio n).eventually_all.2 fun m _ => (closed.move (σ.J m)).eventually ((closed.quot simple).and (simple.and (closed.ext (closed.quot simple))))] with P p q w h
  exact ⟨(h.fits b p.1 fun m l _ z => ((q m l).1 z).1).weaken (mul_le_mul_of_nonneg_right (by linarith [c.coe_nonneg, C.coe_nonneg]) p.1.frame.nonneg),
    h.drops ring b p.1 fun m l => (q m l).2.imp_left And.left⟩

variable (count : Q.Countable) (b : Blocks Q) (π : Fin 3 ↪ B) {𝒰 : Ultrafilter α} (X : α → Case K Φ Arr B J I E Q) {o : I}

theorem deepLattice_layout : ((layout (K := K) (Φ := Φ) (Arr := Arr) (J := J) (I := I) (E := E) (some ∘ π)).levels (Λ := Φ)).HasCompatibleIndexing π (.op <| .own ·) := by rintro m (_ | _ | _) <;> rfl

namespace Case

abbrev spans (s i) := ((X i).cube count b (some ∘ π)).word s

variable {X}

theorem isBox {R : α → Rule Arr B} (pos : 0 < (c : ℝ)) (idem : ∀ i, IsIdempotentElem ((X i).F.letter (.inl o) : Φ)) (len : ∃ r > 0, Tendsto (X · |>.len) 𝒰 (𝓝 r))
    (good : ∀ n, ∀ η > 0, ∀ᶠ i in 𝒰, letI Y := (X i).cube count b (some ∘ π); Y.Fits n η c C (R i) ∧ Y.Drops (R i) n η c C) :
    IsBox (layout (some ∘ π)).levels R (.op <| .own ·) o 𝒰 c C (spans count b π X) where
  valid s i := ((X i).cube count b _).valid_word s
  peeling n := Cube.peeling pos (good n · · |>.mono fun _ => And.left) (good n · · |>.mono fun _ => And.right)
  len := len.imp fun _ => .imp_right (·.congr (X · |>.P.len_bot.symm))
  withLetters s i := by
    refine ⟨(X i).isWord .., fun m k a => congrArg (Pair.act _) (if_congr (by simp [Layout.Within, layout])
      (by rw [(X i).ω_eq _ _ _ (by simp), (X i).ω_eq _ _ _ (by simp)]; rfl) rfl), fun m k => ?_⟩
    refine (act_mul (Cube.op_mem ..) (Cube.op_mem ..)).symm.trans (congrArg _ ?_)
    simp only [Cube.op]; split_ifs
    · rw [(X i).ω_eq _ _ _ (by simp)]; exact ((idem i).map (moveHom _)).map (X i).P.φ
    · rfl

def values (X : Case K Φ Arr B J I E Q) (n : ℕ) : Words.Sym (Name K Φ Arr J I E) Φ → Φ := (X.F.setup J b (some ∘ π)).restrictedSymbolValue (.range n) univ

theorem spans_op (X : Case K Φ Arr B J I E Q) (zero : X.w = 0) (g) : (X.cube count b (some ∘ π)).op (.range n) g = X.P.φ (X.values b π n g) := by
  obtain g | _ | _ | _ := g <;> simp only [Cube.op, values, Setup.restrictedSymbolValue, mem_univ, true_and, apply_ite X.P.φ, map_zero]
  obtain ⟨j, rfl⟩ | no := _root_.em (∃ j, g = .own (.inr (.inl j)))
  exacts [by simp [X.ω_wild, zero, setup, value], by rw [X.ω_eq _ _ _ (not_exists.1 no)]; rfl]

theorem spans_act (X : Case K Φ Arr B J I E Q) (zero : X.w = 0) (y) : FreeRing.lift (X.values b π n) y ∈ Subring.closure {x | Acts X.Λ ((Finset.range n).sup (X.F.rings b)) x} ∧
    ((X.cube count b (some ∘ π)).word (.range n)).act y = Pair.act _ (X.P.φ (FreeRing.lift (X.values b π n) y)) := by
  let σ := X.F.setup J b (some ∘ π)
  have mem := (Subring.closure_le (t := .comap X.P.φ ((X.cube count b (some ∘ π)).pair (.range n)).ring)).2 fun _ => X.P.mem_ring (σ.rings (.range n)).tame
  induction y with
  | neg_one => exact ⟨by simp, by simp only [map_neg, map_one]; exact Pair.ext fun _ => by rw [act_cls (neg_mem (one_mem _))]; rfl⟩
  | of g =>
    refine ⟨?_, by simp [X.spans_op count b π zero]⟩
    obtain g | _ | _ | _ := g <;> simp only [FreeRing.lift_of, values, Setup.restrictedSymbolValue, zero_mem]
    split_ifs with h; exacts [Subring.subset_closure (σ.mem h.2), zero_mem _]
  | add _ _ p q => simp only [map_add, p.2, q.2]; exact ⟨add_mem p.1 q.1, (act_add (mem p.1) (mem q.1)).symm⟩
  | mul _ _ p q => simp only [map_mul, p.2, q.2]; exact ⟨mul_mem p.1 q.1, (act_mul (mem p.1) (mem q.1)).symm⟩

variable (X) in
def own (m : ℕ) : Set (Words.Sym (Name K Φ Arr J I E) Φ) :=
  .op '' {g | (∀ k ≠ m, (layout (some ∘ π)).tag k g = 1) ∧ ∀ i, Lies (range (b.of (.copy m))) ((X i).F.value b g)}

def generic (zero : ∀ i, (X i).w = 0)
    (rank : ∀ y, Alike 𝒰 (spans count b π X (.range n) · |>.type (.image y)) fun i => ‖FreeRing.lift ((X i).values b π n) y‖ * (spans count b π X (.range n) i).space.len) :
    Generic Φ (layout (some ∘ π)).levels (.op <| .own ·) 𝒰 (spans count b π X (.range n)) (own b π X) :=
  have on {i S g} (h : Lies S ((X i).F.value b g)) : Lies S ((X i).values b π n (.op g)) := by simp only [values, Setup.restrictedSymbolValue]; split_ifs; exacts [h, lies_zero]
  { val i := (X i).values b π n
    const := (moveHom (even.trans (b.of .constants))).comp (emb K Φ).toRingHom
    sites := even.trans (b.of .constants)
    block m := range (b.of (.copy m))
    apart _ _ n := b.disjoint (by simpa)
    aside m := (b.disjoint (a := .constants) (c := .copy m) nofun).mono_left (range_comp_subset_range even (b.of .constants))
    val_const _ _ := ite_eq_left ⟨trivial, fun _ _ => rfl⟩
    lies_const h := lies_move _ (show Lies _ (emb K Φ _) from h.imp fun _ => .imp_right <| .imp_right fun k g e => ((emb K Φ).map_smul' g _).symm.trans (congrArg _ (k g e)))
    lies i := by rintro _ _ ⟨_, h, rfl⟩; exact on (h.2 i)
    tag := by rintro _ k _ ⟨_, h, rfl⟩; exact h.1 k
    arr m a := ⟨.arr m a, ⟨fun _ n => ite_eq_right n.symm, (X · |>.F.lies_range_copy_value b a)⟩, rfl⟩
    letter m z := ⟨.own (.inr (.inr (m, z))), ⟨fun _ n => ite_eq_right n.symm, fun i => b.lies_copy ((X i).F.own _)⟩, rfl⟩
    comm {i _ _} h := Pair.commute (by simpa only [(X i).spans_op count b π (zero i)] using h.map (X i).P.φ)
    rank := rank
    other := by
      rintro (g | _ | _ | _) <;> try exact .inr fun _ => lies_zero
      suffices (∃ a, .own (.inl a) = g) ∨ ∀ i, ∃ S, Lies S ((X i).F.value b g) ∧ Disjoint S (range (b.of .constants)) from
        this.imp (.imp fun _ => congrArg _) fun h i => let ⟨_, l, d⟩ := h i; on (l.mono (d.mono_right (range_comp_subset_range even (b.of .constants))).subset_compl_right)
      have d (m) := b.disjoint (a := .copy m) (c := .constants) nofun
      obtain ⟨m, a⟩ | (a | _ | ⟨m, _, _⟩) | ⟨m, _, _⟩ | ⟨s, x⟩ := g
      exacts [.inr fun i => ⟨_, (X i).F.lies_range_copy_value b a, d m⟩, .inl ⟨a, rfl⟩, .inr fun _ => ⟨∅, lies_zero, by simp⟩, .inr fun i => ⟨_, b.lies_copy ((X i).F.own _), d m⟩,
        .inr fun _ => ⟨_, (lies_range ..).mono b.range_copy, (b.aside _).union_left (d m)⟩, .inr fun i => ⟨_, (X i).F.lies_ring b s x,
          (Finset.disjoint_sup_left.2 fun m _ => (d m).mono_left (image_subset_range ..)).union_left (b.disjoint nofun)⟩] }

variable (J) in
abbrev ofLat (F : Letters Arr I E Λ Q) (R : Rule Arr B) (P : Lat Λ) : Case K Φ Arr B J I E Q := ⟨Λ, F, R, P, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩

end Case

theorem Lat.IsDeep.tendsto_word {l : Filter α} {P : α → Lat Λ} {𝓐} (h : IsDeep l P 𝓐) (F : Letters Arr I E Λ Q) (R : Rule Arr B) (mem : (Finset.range n).sup (F.rings b) ∈ 𝓐) (y) :
    letI X (i) := Case.ofLat J F R (P i); letI W := Case.spans count b π X (.range n)
    Alike l (W · |>.type (.image y)) fun i => ‖FreeRing.lift ((X i).values b π n) y‖ * (W i).space.len := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty α; · exact tendsto_of_isEmpty
  have key (i) := (Case.ofLat J F R (P i)).spans_act (n := n) count b π rfl y
  exact (h.tendsto_act mem (key i).1).congr fun i => by rw [Pi.sub_apply, Ops.type_image, (key i).2]; rfl

end FormsAsCovers.Summit.Far.Words
