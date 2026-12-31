import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SiteIndependence

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Pair Filter Topology Letters Classical
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K Φ Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} {c C : NNReal}

theorem Ops.type_comap_eq {G H : Type} {V V'} {X : Ops G V} {Y : Ops G V'} (e : X.type = Y.type) (j : H → G) : (X.comap j).type = (Y.comap j).type := funext fun p => by
  rw [X.type_subst (.of <| j ·) (by simp), Y.type_subst (.of <| j ·) (by simp), e]

omit [Serves K Φ] in
theorem Lat.len_bot {Λ : Degrees K Φ} (P : Lat Λ) : (P.pair isRing_bot.tame).space.len = P.base.space.len := by
  have bot (Z) : times P.φ (⊥ : Subring Φ) Z = Z := (times_le.2 fun _ m => bot_le (a := subspaceStabilizer₂ P.φ Z) m).antisymm (le_times (one_mem _))
  simp only [len_eq, Gauge.real, pair, word, Gauge.closure_left, Gauge.closure_right, bot]

theorem ratio_near {x y a b m s ε : ℝ} (p : 0 < m) (l : m ≤ b) (x0 : 0 ≤ x) (le : x ≤ y) (h : |x - a| ≤ m * ε / 4) (k : |y - b| ≤ m * ε / 4) (e : |x / y - s| ≤ ε / 2) :
    |a / b - s| ≤ ε := by
  have q := p.trans_le l
  have eq : x / y * y = x := div_mul_cancel_of_imp fun z => by linarith
  have r := div_nonneg x0 (x0.trans le)
  have r' := div_le_one_of_le₀ le (x0.trans le)
  have big := mul_le_mul_of_nonneg_right l ((abs_nonneg _).trans e)
  simp only [abs_le] at h k e ⊢
  suffices x / y - ε / 2 ≤ a / b ∧ a / b ≤ x / y + ε / 2 by constructor <;> linarith [this.1, this.2, e.1, e.2]
  rw [le_div_iff₀ q, div_le_iff₀ q]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left k.1 r, mul_le_mul_of_nonneg_left k.2 r, mul_le_mul_of_nonneg_right r' (show 0 ≤ m * ε by linarith [k.1, k.2]), h.1, h.2]

theorem Letters.pair_eq {Λ : Degrees K Φ} (F : Letters Arr I E Λ Q) (b : Blocks Q) (P : Lat Λ) (k) {A : Subring Φ} (t : Λ.IsTame A) (e : A = F.rings b k) :
    P.pair t = (P.move (b.copy k)).pair F.isRing.tame := by
  suffices ∀ {Z}, P.Between Z → P.span A Z = (P.move (b.copy k)).span F.ring Z from eq_of (this P.between_hi) (this P.between_lo)
  intro Z z
  subst e
  obtain ⟨j, eq⟩ := exists_half (J := b.copy k) fun _ i => ite_mem.2 ⟨fun _ => i, fun _ => b.even _ i⟩
  refine le_antisymm (le_trans (b := (P.move (onOdd b k)).span F.ring Z) (Gauge.closure_mono _ (times_le.2 ?_)) ?_)
    (Gauge.closure_mono _ (times_le.2 fun _ i _ => mem_times (φ := P.φ) (F.copy_mem b i)))
  · rintro _ ⟨x, i, rfl⟩ v; exact mem_times (φ := (P.move (onOdd b k)).φ) i
  rw [Lat.Between.span_eq (P := P.move (onOdd b k)) (Q := even '' (range j)ᶜ) ⟨z.lo, z.hi, fun m => z.stable (Λ.copy _ m)⟩ F.isRing
    (fun h => sites_large ((h.preimage j.injective).mono fun _ _ => by simp)) (odd_even.mono F.isRing.subset (image_subset_range ..))]
  refine Gauge.closure_mono _ (times_le.2 fun y ⟨m, off⟩ v i => ?_)
  obtain ⟨T, sub, count, l⟩ := ((F.isRing.lies m).inter off).exists_countable
  have inv {t} (i : even t ∈ T) : j (Function.invFun j t) = t := Function.invFun_eq (by simpa using (sub i).2)
  obtain ⟨g, same⟩ := Site.exists_extend (count.preimage even.injective) (f := Function.invFun j) fun _ p _ q e => (inv p).symm.trans (e ▸ inv q)
  have : move (b.copy k) (onEven g • y) = move (onOdd b k) y := by
    rw [smul_eq_move, move_move]
    refine move_congr l fun t i => ?_
    obtain s | ⟨t, rfl⟩ := (sub i).1
    · exact (congrArg (b.copy k) (onEven_eq g (F.isRing.subset s))).trans ((F.copy_eq b s).trans (ite_eq_left (F.isRing.subset s)).symm)
    · simp [← eq, same t i, inv i, onOdd_even]
  exact (congrArg (P.φ · v ∈ times (P.move (b.copy k)).φ F.ring Z) this).mp (mem_times (φ := (P.move (b.copy k)).φ) (F.isRing.copy g m) i)

variable (K Φ Arr B J I E Q) in
structure Case : Type 1 where
  Λ : Degrees K Φ
  F : Letters Arr I E Λ Q
  R : Rule Arr B
  P : Lat Λ
  w : J → Module.End P.V.R P.N
  keeps (j : J) : w j ∈ P.base.ring
  comm (j : J) (y : Φ) : Lies Qᶜ y → Commute (w j) (P.φ y)

variable (J I E) in
abbrev Slot := J ⊕ Fin 3 × (I ⊕ E)

def Slot.name (k : ℕ) : Slot J I E → Name K Φ Arr J I E
  | .inl j => .own (.inr (.inl j))
  | .inr (b, .inl i) => .own (.inr (.inr (k, b, i)))
  | .inr (b, .inr e) => .shared k b e

namespace Case

variable (X : Case K Φ Arr B J I E Q) (count : Q.Countable) (b : Blocks Q) (part : Fin 3 → Option B)

def len : ℝ := X.P.base.space.len

abbrev single : Ops (Arr ⊕ Slot J I E) X.P.V := (X.P.pair X.F.isRing.tame).ops
  (Sum.elim (fun a => X.P.φ (move X.F.J (X.F.arrow a))) (Sum.elim X.w fun i => X.P.φ (X.F.letter i.2)))

abbrev lift := (X.R.nonempty fun _ : Unit => X.single.comap .inl).choose.word () (X.single.op <| .inr ·) (Sum.elim 1 fun i => (part i.1).elim 0 .of)

theorem wild : Q.Countable → (X.F.setup J b part).Wild X.P fun | .own (.inr (.inl j)) => X.w j | _ => 0 := fun count =>
  ⟨fun g => by split; exacts [X.keeps _, zero_mem _], fun g => ⟨Q, le_rfl, count, by split; exacts [X.comm _, by simp]⟩⟩

abbrev cube := (X.wild b part count).cube

theorem ω_wild (j) : (X.cube count b part).ω (.own (.inr (.inl j))) = X.w j := by simp [Setup.Wild.cube, setup, value, layout]

theorem ω_eq {g} (h : ∀ j, g ≠ .own (.inr (.inl j))) : (X.cube count b part).ω g = X.P.φ (X.F.value b g) :=
  add_eq_left.2 (ite_eq_right_iff.2 fun _ => by obtain _ | (_ | _ | _) | _ | _ := g <;> first | rfl | exact (h _ rfl).elim)

theorem isWord (s) : IsWord (((X.cube count b part).word s).comap (.op <| .own ·)).act := by
  have comm {g h} (k : Commute ((X.cube count b part).ω (.own g)) ((X.cube count b part).ω (.own h))) :
      letI Y := ((X.cube count b part).word s).comap (.op <| .own ·); Commute (Y.act (.of g)) (Y.act (.of h)) := by
    simp only [Ops.act_of, Cube.op]; apply Pair.commute; split_ifs <;> simp [k]
  have apart {g h : Name K Φ Arr J I E} {p q} (x : ∀ j, g ≠ .own (.inr (.inl j))) (y : ∀ j, h ≠ .own (.inr (.inl j))) (u : Lies (range (b.of p)) (X.F.value b g))
      (v : Lies (range (b.of q)) (X.F.value b h)) (ne : p ≠ q) : Commute ((X.cube count b part).ω g) ((X.cube count b part).ω h) := by
    rw [X.ω_eq count b part x, X.ω_eq count b part y]; exact (u.apart v (b.disjoint ne)).commute.map _
  have wild (j) {g : Name K Φ Arr J I E} {p} (x : ∀ j, g ≠ .own (.inr (.inl j))) (u : Lies (range (b.of p)) (X.F.value b g)) :
      Commute ((X.cube count b part).ω (.own (.inr (.inl j)))) ((X.cube count b part).ω g) := by
    rw [X.ω_eq count b part x, ω_wild]; exact X.comm j _ (u.mono (b.aside p).subset_compl_left)
  refine ⟨?_, fun a x => comm ?_, fun j x => comm (wild j (by simp) (b.lies_copy (X.F.own x.2.2))),
    fun {x y} ne => comm (apart (by simp) (by simp) (b.lies_copy (X.F.own x.2.2)) (b.lies_copy (X.F.own y.2.2)) (by simpa))⟩
  · let φ := X.P.φ.comp ((moveHom (even.trans (b.of .constants))).comp (emb K Φ : K →+* Φ))
    have eq (a) : (X.cube count b part).op s (.op (.own (.inl a))) = φ a := (ite_eq_left fun _ _ => rfl).trans (X.ω_eq count b part (by simp))
    have mem (a) := eq a ▸ (X.cube count b part).op_mem s (.op (.own (.inl a)))
    exact ⟨.mk' ⟨⟨fun a => Pair.act _ (φ a), by simp⟩, fun x y => by simp only [map_mul, act_mul (mem x) (mem y)]⟩ fun x y => by simp [act_add (mem x) (mem y)],
      fun a => (Ops.act_of _).trans (congrArg ((X.cube count b part).pair s).act (eq a))⟩
  obtain j | x := x
  exacts [(wild j (by simp) (X.F.lies_const b a)).symm, apart (by simp) (by simp) (X.F.lies_const b a) (b.lies_copy (X.F.own x.2.2)) (by simp)]

theorem exists_lift (k) : ∃ (V : _) (Y : Ops _ V), Y.type = X.R.type (layout part).levels [k] ((X.cube count b part).word {k}) ∧
    (Y.comap (.op <| Slot.name k ·)).type = (X.lift part).type := by
  let W := (X.cube count b part).word {k}
  let L : Layout (Words.Sym (Name K Φ Arr J I E) Φ) Arr B := (layout part).levels
  let j : Arr ⊕ Slot J I E → Words.Sym (Name K Φ Arr J I E) Φ := Sum.elim (L.arr k) (.op <| Slot.name k ·)
  let x : Arr ⊕ Slot J I E → Φ := Sum.elim (fun a => move X.F.J (X.F.arrow a)) (Sum.elim 0 (X.F.letter ·.2))
  let w : Arr ⊕ Slot J I E → _ := Sum.elim 0 (Sum.elim X.w 0)
  have comm (g y) (l : Lies Qᶜ y) : Commute (w g) (X.P.φ y) := by obtain _ | _ | _ := g <;> simp [w, X.comm _ _ l]
  have op (g) : (X.cube count b part).op {k} (j g) = X.P.φ (move (b.copy k) (x g)) + w g := by
    obtain _ | _ | ⟨_, _ | _⟩ := g <;> refine (ite_eq_left fun m no => by simp [layout, Slot.name, Finset.notMem_singleton.1 no |>.symm]).trans ?_ <;>
      simp [x, w, Slot.name, Setup.Wild.cube, setup, value, layout, ← moveHom_apply]
  have one : X.single = (X.P.pair X.F.isRing.tame).ops fun g => X.P.φ (x g) + w g := congrArg _ (funext (by rintro (_ | _ | _) <;> simp [x, w]))
  have pair := X.F.pair_eq b X.P k ((X.F.setup J b part).rings {k}).tame Finset.sup_singleton
  have same : (W.comap j).type = X.single.type := by
    rw [one, Lat.type_move (J := b.copy k) _ count (fun _ i => ite_eq_left i) comm ?_ fun g => pair ▸ op g ▸ (X.cube count b part).op_mem {k} (j g), ← pair]
    · exact congrArg (Ops.type <| Pair.ops _ ·) (funext op)
    rintro (a | i | i) <;> simp only [x, w, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, add_zero, zero_add]
    · exact X.P.mem_ring _ ((X.F.central a).imp X.F.move_mem (.imp (.imp fun _ => X.Λ.copy _) fun l y _ => ((lies_move _ l).apart (Nominal.lies y) (by simp)).commute))
    · have d := odd_even.mono X.F.isRing.subset X.F.subset
      exact ⟨X.P.between_hi.natural X.F.isRing count d (fun y _ => X.comm i y) (X.keeps i).1, X.P.between_lo.natural X.F.isRing count d (fun y _ => X.comm i y) (X.keeps i).2⟩
    · exact X.P.mem_ring _ (.inl (X.F.letter _).2)
  have tag : (fun g => L.tag k (j (.inr g))) = Sum.elim (1 : J → FreeRing B) fun i => (part i.1).elim 0 .of := funext (by rintro (_ | ⟨_, _ | _⟩); exacts [rfl, ite_eq_left rfl, ite_eq_left rfl])
  have := X.R.unique (X.R.isLift_stage (L := L) (m := k) (X := W)) (X.R.nonempty fun _ : Unit => X.single.comap .inl).choose_spec Sum.inl (L.tag k <| j ·) (i := ()) (i' := ())
    (W.comap j).op X.single.op rfl rfl (fun g => (X.cube count b part).valid_word {k} k (j g)) (by
      rintro (_ | i | i) ne a
      exacts [(ne (ite_eq_left rfl)).elim, Pair.commute (X.comm i _ ((lies_range ..).mono X.F.aside.subset_compl_left)), Pair.commute ((X.F.comm i.2 a).map X.P.φ)])
    one_pos (same.trans (one_smul ..).symm)
  refine ⟨_, (X.R.stage L k W).word () W.op (L.tag k), rfl, ?_⟩
  rw [lift, ← tag]
  exact Ops.type_comap_eq (this.trans (one_smul ..)) .inr

variable (c C) in
def Flat (𝒰 : Filter (Case K Φ Arr B J I E Q)) : Prop := ∀ k n S, ∀ y ∈ polys (Sym.op '' late k S), ∀ δ > 0, ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰,
  ∃ f : (X.cube count b part).Fits (k + n) δ c C X.R, f.tower.Holds c (2 * C) k n (.op '' early k S) (.op '' late k S) y

theorem flat_bind (pos : 0 < (c : ℝ)) {α : Type*} {𝒪 : Filter α} {Λ : α → Degrees K Φ} (F : ∀ a, Letters Arr I E (Λ a) Q) {R : α → Rule Arr B} {𝓕 : ∀ a, Filter (Lat (Λ a))}
    {𝒰 : α → Filter (Case K Φ Arr B J I E Q)} (bound : ∀ a, (R a).Bounded C) (closed : ∀ a, Lat.Closed (𝓕 a))
    (le : ∀ a {p : _ → Prop}, (∀ᶠ P in 𝓕 a, ∀ w h k, p ⟨_, F a, R a, P, w, h, k⟩) → ∀ᶠ X in 𝒰 a, p X)
    (simple : ∀ n, ∀ η > 0, ∀ᶠ a in 𝒪, ∀ᶠ P in 𝓕 a, ((F a).setup J b part).Simple (R a) η c C n P)
    (adds : ∀ k n S, ∀ y ∈ polys (Sym.op '' late k S), ∀ η > (0 : ℝ), ∀ᶠ a in 𝒪, ∀ᶠ P : Lat (Λ a) in 𝓕 a, ∀ ⦃Z⦄ (z : P.Between Z), letI σ := (F a).setup J b part
      letI q (P : Lat (Λ a)) := (R a).gauge (layout part).levels (.range' k n) y (P.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) (late k S)))
      q z.sub + q z.quot ≤ q P + η) : Flat c C count b part (𝒪.bind 𝒰) := fun k n S y m δ p => by
  obtain ⟨D, holds⟩ := Setup.exists_holds pos C k n
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p D
  rw [eventually_bind]
  filter_upwards [simple (k + n) η q, adds k n S 0 (zero_mem _) η q, adds k n S y m η q] with a simple zero adds
  refine le a ((holds (y := y) (η := η) (bound a) (closed a) ((F a).cut b part k n S) small.le simple ((zero.and adds).mono fun _ h => by simpa only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] using h)).mono fun P h w _ _ => h _ fun g i => ?_)
  split
  exacts [i.elim, rfl]

variable (c) in
structure IsLimit (𝒰 : Filter (Case K Φ Arr B J I E Q)) (𝒲 : Ultrafilter (Tuple (Words.Sym (Name K Φ Arr J I E) Φ))) : Prop where
  ordered : IsOrdered (𝒲.map (.comap (.op <| .own ·)))
  rank (a : FreeRing _) : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰,
    |X.R.type (layout part).levels (.range n) ((X.cube count b part).word (.range n)) (.image a) / (c ^ n * X.len) - rank 𝒲 a| ≤ ε
  term (k : ℕ) ⦃T : Set (Slot J I E)⦄ ⦃U : Formula _⦄ : Made T U → Tendsto (fun X : Case K Φ Arr B J I E Q => (X.lift part).space.dim (U (X.lift part).tuple) / (c * X.len)) 𝒰
    (𝓝 (share (𝒲.map (.comap (.op <| Slot.name k ·))) U))

set_option maxHeartbeats 800000 in
theorem exists_limit (pos : 0 < (c : ℝ)) {𝒰 : Ultrafilter (Case K Φ Arr B J I E Q)} (flat : Flat c C count b part 𝒰.toFilter) {μ : ℝ} (μ0 : 0 < μ)
    (large : ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰, μ ≤ X.len) : ∃ 𝒲, IsLimit c count b part 𝒰.toFilter 𝒲 := by
  let L : Layout (Words.Sym (Name K Φ Arr J I E) Φ) Arr B := (layout part).levels
  let W (i : ℕ × Case K Φ Arr B J I E Q) := (i.2.cube count b part).word (.range i.1)
  have size (n) {ε} (p : 0 < ε) : ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰, |X.R.type L (.range n) (W (n, X)) (.image 1) - c ^ n * X.len| ≤ ε := by
    obtain ⟨D, h⟩ := Cube.exists_len pos C 0 n
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (D + c ^ n)
    filter_upwards [flat 0 n ∅ 0 (zero_mem _) δ q] with X ⟨f, _⟩
    replace h := h f
    obtain ⟨x, y⟩ := f.near (Finset.empty_subset (.range n)) (by simp)
    generalize incl ((X.cube count b part).pair.mono (Finset.empty_subset (.range n))) = ι at x y
    rw [zero_add, ← Finset.range_eq_Ico, ← List.range_eq_range', abs_le] at h
    have e := codim_eq ι
    rw [show ((X.cube count b part).pair ∅).space.len = X.len from X.P.len_bot] at e
    have := pow_pos pos n
    exact abs_le.2 ⟨by nlinarith [h.1, codim_nonneg ι], by nlinarith [h.2, ((X.cube count b part).pair ∅).space.dim_nonneg ι.ker]⟩
  obtain ⟨V, Y, type, ordered⟩ := exists_ordered pos (2 * C) L (.op <| .own ·) (·.2.R) W (fun n => 𝒰.map (n, ·)) Prod.fst (fun _ => eventually_map.2 (.of_forall fun _ => rfl))
    (by rintro m (_ | _ | _) i; exacts [rfl, rfl, ite_eq_right i]) (fun _ => Cube.valid_word _ _) (fun i => i.2.isWord ..)
    (fun n => ⟨c ^ n * μ / 2, by positivity, eventually_map.2 <| ((size n (ε := c ^ n * μ / 2) (by positivity)).and large).mono fun X h => by
      linarith [(abs_le.1 h.1).1, mul_le_mul_of_nonneg_left h.2 (pow_pos pos n).le]⟩) <| by
    rintro _ k n rfl S -
    have sub : (fun g => Sym.op (Name.own g)) '' on Sᶜ False (Ici k) ⊆ (Sym.op '' late k S : Set (Words.Sym (Name K Φ Arr J I E) Φ)) := image_subset_iff.2 fun g i => ⟨.own g, i, rfl⟩
    refine ⟨.op '' early k S, image_subset_iff.2 fun g i => ⟨.own g, i, rfl⟩, _, sub, fun y m η p => eventually_map.2 ?_⟩
    obtain ⟨δ, q, rfl⟩ : ∃ δ > 0, ((k + n : ℕ) + 1) * (1 + C + c) * δ = η := ⟨_, by positivity, mul_div_cancel₀ η (by positivity)⟩
    exact (flat k n S _ (polys_mono sub (map_mem m (mapsTo_image ..))) δ q).mono fun X ⟨f, h⟩ => ⟨_, f.tower, h⟩
  have limit {H : Type} (j : H → _) (U : Formula H) (f : ℕ → Case K Φ Arr B J I E Q → ℝ)
      (h : ∀ᶠ n in atTop, ∀ ε > 0, ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰, |(Y (n, X)).space.dim (U ((Y (n, X)).comap j).tuple) - f n X| ≤ ε) (ε) (p : 0 < ε) :
      ∀ᶠ n in hyperfilter ℕ, ∀ᶠ X : Case K Φ Arr B J I E Q in 𝒰,
        |f n X / (c ^ n * X.len) - share ((((hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)).map (Y · |>.tuple)).map (.comap j)) U| ≤ ε := by
    have := eventually_bind.1 (eventually_map.1 (eventually_map.1 (Metric.tendsto_nhds.1
      (tendsto_share ((((hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)).map (Y · |>.tuple)).map (.comap j)) U) _ (half_pos p))))
    filter_upwards [this, Nat.hyperfilter_le_atTop h] with n near h
    have q : 0 < c ^ n * μ * ε / 4 := by positivity
    filter_upwards [eventually_map.1 near, h _ q, size n q, large] with X near h size large
    rw [← (type (n, X)).2, Ops.type_one] at size
    replace near := (congrArg (fun Z : Tuple H => dist (Z.X.dim (U Z) / Z.X.len)
      (share ((((hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)).map (Y · |>.tuple)).map (.comap j)) U)) ((Y (n, X)).tuple_comap j)).ge.trans_lt near
    exact ratio_near (by positivity) (mul_le_mul_of_nonneg_left large (pow_pos pos n).le) (Bound.Flat.Mod.dim_nonneg ..) (Bound.Flat.Mod.dim_le ..) h size near.le
  refine ⟨_, ordered, fun a => ?_, fun k T U m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  · have := limit id (·.X.im a) (fun n X => X.R.type L (.range n) (W (n, X)) (.image a)) (.of_forall fun n ε p => .of_forall fun X => by
      rw [← (type (n, X)).2, Ops.type_image]; exact (abs_eq_zero.2 (sub_self _)).trans_le p.le)
    rwa [show Tuple.comap (G := Words.Sym (Name K Φ Arr J I E) Φ) id = id from funext fun Z =>
      congrArg (fun a => (⟨Z.V, Z.X.M, Z.X.finite, a⟩ : Tuple _)) (FreeRing.hom_ext (g := Z.X.act) (by simp)), Ultrafilter.map_id] at this
  suffices h : _ by
    obtain ⟨n, h⟩ := (limit (.op <| Slot.name k ·) U (fun n X => c ^ n * ((X.lift part).space.dim (U (X.lift part).tuple) / c)) h ε p).exists
    simpa only [mul_div_mul_left _ _ (pow_pos pos n).ne', div_div, Metric.mem_closedBall, Real.dist_eq] using h
  filter_upwards [eventually_ge_atTop (k + 1)] with n le ε p
  obtain ⟨n, rfl⟩ := exists_add_of_le le
  obtain ⟨U', made, same⟩ := exists_renamed (fun g => (Sym.op (Slot.name k g) : Words.Sym (Name K Φ Arr J I E) Φ)) m
  obtain ⟨D, later⟩ := exists_abs_dim_sub_le (A := Arr) (B := B) pos (2 * C) (made_mono (T := .op '' early (k + 1) ∅) made
    (image_subset_iff.2 fun g _ => ⟨_, by obtain _ | ⟨_, _ | _⟩ := g <;> simp [Slot.name, early], rfl⟩)) (k + 1) n
  obtain ⟨D', close⟩ := exists_close (made_mono (T := .op '' {g | (layout part).Within {k} g}) made
    (image_subset_iff.2 fun g _ => ⟨_, fun m no => by obtain _ | ⟨_, _ | _⟩ := g <;> simp [Slot.name, layout, (Finset.notMem_singleton.1 no).symm], rfl⟩))
  obtain ⟨D'', single⟩ := Cube.exists_single pos C le
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (D * (((k + 1 + n : ℕ) + 1) * (1 + C + c)) + c ^ n * (D' * D''))
  filter_upwards [flat (k + 1) n ∅ 0 (zero_mem _) δ q] with X ⟨f, holds⟩
  obtain ⟨⟨_, Z, -, e⟩, _, Z', e', lift⟩ := And.intro (X.R.exists_word ((X.cube count b part).valid_word (.range (k + 1 + n))) (.range (k + 1))) (X.exists_lift count b part k)
  replace later := abs_le.1 (later f.tower holds e (type (k + 1 + n, X)).2)
  replace close := abs_le.1 (close (X := Z') (Y := Z) (pow_pos pos k).le (e ▸ e' ▸ single f))
  rw [same Z', dim_congr (lift.trans (one_smul ℝ _).symm) m, one_mul] at close
  rw [← same, show (c : ℝ) ^ (k + 1 + n) = c ^ n * c ^ k * c by ring, mul_assoc, mul_div_cancel₀ _ pos.ne', abs_le]
  constructor <;> linarith [later.1, later.2, mul_le_mul_of_nonneg_left close.1 (pow_pos pos n).le, mul_le_mul_of_nonneg_left close.2 (pow_pos pos n).le]

end Case

end FormsAsCovers.Summit.Far.Words
