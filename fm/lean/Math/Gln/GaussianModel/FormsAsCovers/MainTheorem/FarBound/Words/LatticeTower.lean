import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.WildSubmoduleLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftTerms

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Function Pair Set
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K Φ G Arr B : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {L : Layout G Arr B} {R : Rule Arr B} {η : ℝ} {c C : NNReal} {n : ℕ}

open Classical

theorem lies_range (J : Site ↪ Site) (x : Φ) : Lies (range J) (move J x) := image_univ ▸ lies_move J (Nominal.lies x)

theorem Layout.not_wild (L : Layout G Arr B) (m a) : ¬∀ j, L.tag j (L.arr m a) = 1 := fun h => by simpa using (L.within_arr_iff_mem (s := ∅)).1 fun j _ => h j

theorem System.subst_image (φ : FreeRing G →+* FreeRing G) (y) : (System.image y).subst φ = .image (φ y) := congrArg (System.mk _) (Subsingleton.elim ..)

theorem Rule.gauge_zero (R : Rule Arr B) {V l} {X : Ops G V} (v : L.Valid X) : R.gauge L l 0 X = R.type L l X (.image 1) := by
  obtain ⟨_, Y, -, e⟩ := R.exists_word v l
  simp [gauge, ← e, Y.type_image (y := 0)]

theorem Pair.eq_of {V N} [AddCommGroup N] [Module (Values.R V) N] {P Q : Pair N V} (a : P.hi = Q.hi) (b : P.lo = Q.lo) : P = Q := by cases P; cases Q; congr

theorem Cube.Fits.weaken {V N Λ δ} [AddCommGroup N] [Module (Values.R V) N] {X : Cube Λ N V L} (h : X.Fits n η c C R) (l : η ≤ δ) : X.Fits n δ c C R :=
  ⟨h.bound, h.zero, fun a b => (h.near a b).imp (·.trans l) (·.trans l), fun m lt _ u _ w k => (h.hall m lt u w k).trans (add_le_add_right l _),
    fun s k m i => (h.firm s k m i).imp (·.weaken C.2 h.nonneg le_rfl l) (·.trans (add_le_add_right l _))⟩

theorem Lat.Tight.weaken {P : Lat Λ} {A δ} (h : P.Tight A η) (l : η ≤ δ) : P.Tight A δ :=
  ⟨h.nonneg.trans l, h.ker.trans (ENNReal.ofReal_le_ofReal l), fun _ z => (h.coker z).trans (ENNReal.ofReal_le_ofReal l)⟩

theorem exists_factor {V} {X Y Z : Mod ℤ V} {f : X.M →ₗ[V.R] Y.M} (s : Surjective f) {g : X.M →ₗ[V.R] Z.M} (l : f.ker ≤ g.ker) : ∃ e : Y.M →ₗ[V.R] Z.M, ∀ x, e (f x) = g x :=
  ⟨f.ker.liftQ g l ∘ₗ (f.quotKerEquivOfSurjective s).symm.toLinearMap, by simp⟩

theorem Rule.len_quot_le (R : Rule Arr B) {V} {X Y Z : Ops Arr V} {p f W} (a : X.IsHom Z .univ p) (s : Surjective p) (b : X.IsHom Y .univ f) (w : Y.Stable W) :
    R.len w.quot ≤ R.len Z + R.C * (codim f + (length V).real (p.ker.map f) W) := by
  have u : Y.Stable (p.ker.map f ⊔ W) := ((Ops.Stable.bot.comap a).map b).sup w
  let q : Y.M →ₗ[V.R] u.quot.M := Submodule.mkQ _
  obtain ⟨e, app⟩ : ∃ e : Z.M →ₗ[V.R] u.quot.M, ∀ x, e (p x) = q (f x) :=
    exists_factor s (g := q ∘ₗ f) fun x m => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ⟨x, m, rfl⟩)
  have hom : Z.IsHom u.quot .univ e := fun g m => s.forall.2 fun x => by rw [← a g m, app, app, b g m]; rfl
  have k : u.quot.Stable e.range := Submodule.map_top e ▸ Ops.Stable.top.map hom
  have small : k.quot.space.len ≤ codim f := k.len_quot.trans_le <| (codim_comp p e).1.trans <| by
    simpa [show e ∘ₗ p = q ∘ₗ f from LinearMap.ext app, codim_onto q (Submodule.mkQ_surjective _)] using (codim_comp f q).2
  have size := (R.len_mem (X := u.piece w)).2
  rw [u.len_piece, sup_assoc, sup_idem, ← real_eq_dim] at size
  linarith [(R.len_exact hom k.mkQ (LinearMap.exact_map_mkQ_range e) (Submodule.mkQ_surjective _)).2, (R.len_mem (X := k.quot)).2, mul_le_mul_of_nonneg_left small R.C.coe_nonneg,
    (R.len_exact (u.map w.mkQ).subtype (Ops.IsHom.one.quot w u le_sup_right) (LinearMap.exact_iff.2 ((Submodule.ker_mapQ ..).trans (Submodule.range_subtype _).symm))
      (Submodule.factor_surjective le_sup_right)).2]

namespace Lat

variable {P : Lat Λ} {Q Q' : Pair P.N P.V} {A : Subring Φ}

variable (P Q η) in
structure Close : Prop where
  le : P.base ≤ Q
  nonneg : 0 ≤ η
  ker : length _ (P.hi ⊓ Q.lo) P.lo ≤ .ofReal η
  coker : length _ Q.hi (P.hi ⊔ Q.lo) ≤ .ofReal η

theorem Tight.close (h : P.Tight A η) (t : Λ.IsTame A) : P.Close η (P.pair t) := ⟨⟨le_word, le_word⟩, h.nonneg, h.ker, h.coker P.between_hi⟩

theorem Close.near (h : P.Close η Q) (k : P.Close η Q') (l : Q ≤ Q') : Q.space.dim (incl l).ker ≤ 2 * η ∧ codim (incl l) ≤ 2 * η := by
  have z := h.nonneg
  rw [dim_ker, codim_incl]
  constructor <;> refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_ <;> rw [two_mul, ENNReal.ofReal_add z z]
  · refine ((length P.V).triangle _ ((P.hi ⊔ Q.lo) ⊓ Q'.lo) _).trans (add_le_add ((Gauge.inf_inf ..).trans (by simpa using h.coker)) ?_)
    rw [sup_comm, sup_inf_assoc_of_le _ l.2]
    exact (Gauge.self_sup ..).trans_le ((Gauge.anti_right _ h.le.2).trans k.ker)
  · exact ((Gauge.anti_right _ (sup_le_sup_right h.le.1 _)).trans k.coker).trans le_self_add

theorem Close.len (h : P.Close η Q) : |Q.space.len - P.base.space.len| ≤ 2 * η := by
  obtain ⟨a, b⟩ := Close.near (Q := P.base) ⟨le_rfl, h.nonneg, by simp [Gauge.eq_zero], by simp [Gauge.eq_zero]⟩ h h.le
  exact abs_le.2 ⟨by linarith [codim_eq (incl h.le), codim_nonneg (incl h.le)], by linarith [codim_eq (incl h.le), P.base.space.dim_nonneg (incl h.le).ker]⟩

end Lat

variable (Λ L) in
structure Setup where
  S : ℕ → Set Site
  ring : ℕ → Subring Φ
  isRing (m : ℕ) : Λ.IsRing (S m) (ring m)
  frame : Subring Φ
  tame : Λ.IsTame frame
  arrow : Arr → Φ
  acts (a : Arr) : Acts Λ frame (arrow a)
  J : ℕ → Site ↪ Site
  own (m : ℕ) : S m ⊆ range (J m)
  apart : Pairwise (Disjoint on (range <| J ·))
  moved (m : ℕ) : ∀ y ∈ frame, move (J m) y ∈ ring m
  x : G → Φ
  arr (m : ℕ) (a : Arr) : x (L.arr m a) = move (J m) (arrow a)
  mem {s : Finset ℕ} {g : G} : L.Within s g → Acts Λ (s.sup ring) (x g)
  comm (m : ℕ) (g : G) : L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))
  off {m : ℕ} {g : G} : L.tag m g = 1 → Lies (range (J m))ᶜ (x g)
  shared : Set Site
  aside (m : ℕ) : Disjoint shared (range (J m))

namespace Setup

variable [Serves K Φ] (σ : Setup Λ L) {P : Lat Λ} {w : G → Module.End P.V.R P.N} {s : Finset ℕ}

theorem rings (s : Finset ℕ) : Λ.IsRing (s.sup σ.S) (s.sup σ.ring) := by
  induction s using Finset.cons_induction with
  | empty => exact isRing_bot
  | cons m s no h => simpa only [Finset.sup_cons] using! (σ.isRing m).sup h (Finset.disjoint_sup_right.2 fun j i => (σ.apart (by grind : m ≠ j)).mono (σ.own m) (σ.own j))

variable (P w) in
structure Wild : Prop where
  keeps (g : G) : w g ∈ P.base.ring
  comm (g : G) : ∃ Q ⊆ σ.shared, Q.Countable ∧ ∀ y, Lies Qᶜ y → Commute (w g) (P.φ y)

omit [Serves K Φ] in
theorem wild_zero : σ.Wild P 0 := ⟨fun _ => zero_mem _, fun _ => ⟨∅, by simp⟩⟩

omit [Serves K Φ] in
theorem Wild.commute {σ : Setup Λ L} (h : σ.Wild P w) (g) {y T} (l : Lies T y) (d : Disjoint σ.shared T) : Commute (w g) (P.φ y) :=
  let ⟨_, s, _, k⟩ := h.comm g; k y (l.mono (d.mono_left s).subset_compl_left)

theorem mem_ring {f Q} (m : f ∈ P.base.ring) (c : Q.Countable) (d : ∀ j ∈ s, Disjoint (range (σ.J j)) Q) (comm : ∀ y, Lies Qᶜ y → Commute f (P.φ y)) :
    f ∈ (P.pair (σ.rings s).tame).ring :=
  have d := Finset.disjoint_sup_left.2 fun j i => (d j i).mono_left (σ.own j)
  ⟨P.between_hi.natural (σ.rings s) c d (fun y _ => comm y) m.1, P.between_lo.natural (σ.rings s) c d (fun y _ => comm y) m.2⟩

theorem local_mem {y k T} (m : y ∈ Λ.sec k) (l : Lies T y) (d : ∀ j ∈ s, Disjoint (range (σ.J j)) T) : P.φ y ∈ (P.pair (σ.rings s).tame).ring :=
  let ⟨_, sub, c, l⟩ := l.exists_countable
  σ.mem_ring ⟨P.between_hi.stable m, P.stable m⟩ c (fun j i => (d j i).mono_right sub) fun _ o => (l.apart o disjoint_compl_right).commute.map P.φ

variable {σ} in
def Wild.cube (h : σ.Wild P w) : Cube Φ P.N P.V L where
  pair := ⟨fun s => P.pair (σ.rings s).tame, fun _ _ l => P.pair_mono _ _ (Finset.sup_mono l)⟩
  ω g := P.φ (σ.x g) + if ∀ m, L.tag m g = 1 then w g else 0
  β := P.φ
  mem {s g} i := add_mem (P.mem_ring (σ.rings s).tame (σ.mem i)) <| ite_mem.2 ⟨fun _ => let ⟨_, sub, c, k⟩ := h.comm g
    σ.mem_ring (h.keeps g) c (fun j _ => ((σ.aside j).mono_left sub).symm) k, fun _ => zero_mem _⟩
  comm m g ne a := by
    rw [ite_eq_right (L.not_wild m a), add_zero]
    refine ((σ.comm m g ne a).map P.φ).add_left ?_
    split_ifs
    exacts [σ.arr m a ▸ h.commute g (lies_range ..) (σ.aside m), .zero_left _]
  Late k y := (∃ c, y ∈ Λ.sec c) ∧ Lies (⋃ m < k, range (σ.J m))ᶜ y
  late {k _} := fun ⟨⟨_, m⟩, l⟩ => have d {j} (lt : j < k) := disjoint_compl_right.mono_left (subset_biUnion_of_mem (u := (range <| σ.J ·)) (s := Iio k) lt)
    ⟨fun s sub => σ.local_mem m l fun j i => d (Finset.mem_range.1 (sub i)), fun j lt a => by
      rw [ite_eq_right (L.not_wild j a), add_zero, σ.arr]; exact (l.apart (lies_range ..) (d lt).symm).commute.map P.φ⟩

variable (R c C η n P) in
structure Simple : Prop where
  tight : ∀ s ⊆ Finset.range n, P.Tight (s.sup σ.ring) η
  frame : P.Tight σ.frame η
  le : R.len (P.ops σ.tame σ.arrow) ≤ c * P.base.space.len + η
  lower : c * P.base.space.len - η ≤ R.len (P.ops σ.tame σ.arrow)
  firmOps : ∀ s ⊆ Finset.range n, ∀ m ∈ s, R.LiftContinuousAt C η (P.ops (σ.rings s).tame fun a => σ.x (L.arr m a)).type

variable (R C) in
structure _root_.FormsAsCovers.Summit.Far.Words.Rule.Bounded : Prop where
  le : R.C ≤ C
  zero ⦃V : Values⦄ (Y : Ops Arr V) : (∀ a x, Y.op a x = 0) → R.len Y = 0

theorem pair_le {m} (i : m ∈ s) : (P.move (σ.J m)).pair σ.tame ≤ P.pair (σ.rings s).tame :=
  have le (Z) : (P.move (σ.J m)).span σ.frame Z ≤ P.span (s.sup σ.ring) Z :=
    Gauge.closure_mono _ (times_le.2 fun y k _ => mem_times (φ := P.φ) (x := move _ y) (s.le_sup (f := σ.ring) i (σ.moved m y k)))
  ⟨le _, le _⟩

theorem pair_hom {m} (i : m ∈ s) : ((P.move (σ.J m)).ops σ.tame σ.arrow).IsHom (P.ops (σ.rings s).tame fun a => σ.x (L.arr m a)) .univ (incl (σ.pair_le i)) := fun a _ x =>
  have e : P.φ (σ.x (L.arr m a)) = (P.move (σ.J m)).φ (σ.arrow a) := congrArg P.φ (σ.arr m a)
  (incl_act (σ.pair_le i) (Lat.mem_ring _ _ (σ.acts a)) (e ▸ P.mem_ring (σ.rings s).tame (σ.mem (by simpa))) x).trans (congrArg ((P.pair (σ.rings s).tame).act · _) e.symm)

variable {σ}

theorem Simple.near {m} (p : σ.Simple R η c C n P) (l : s ⊆ .range n) (i : m ∈ s) (q : σ.Simple R η c C n (P.move (σ.J m))) :
    letI f := incl (σ.pair_le (P := P) i); ((P.move (σ.J m)).pair σ.tame).space.dim f.ker ≤ 2 * η ∧ codim f ≤ 2 * η := by
  obtain ⟨a, b, c, d⟩ := q.frame.close σ.tame
  exact Lat.Close.near (P := P) (Q := (P.move (σ.J m)).pair σ.tame) ⟨a, b, c, d⟩ ((p.tight s l).close (σ.rings s).tame) (σ.pair_le i)

theorem Simple.le_len {m} (p : σ.Simple R η c C n P) (l : s ⊆ .range n) (i : m ∈ s) (q : σ.Simple R η c C n (P.move (σ.J m))) :
    c * (P.pair (σ.rings ∅).tame).space.len ≤ R.len (P.ops (σ.rings s).tame fun a => σ.x (L.arr m a)) + 3 * (1 + C + c) * η := by
  have z := p.frame.nonneg
  obtain ⟨a, b⟩ := p.near l i q
  have near := Ops.IsHom.near (X := (P.move (σ.J m)).ops σ.tame σ.arrow) (Y := P.ops (σ.rings s).tame fun a => σ.x (L.arr m a)) (σ.pair_hom i) a b
  have x := Rule.LiftContinuousAt.len_le (X := (P.move (σ.J m)).ops σ.tame σ.arrow) (Y := P.ops (σ.rings s).tame fun a => σ.x (L.arr m a)) (p.firmOps s l m i) near
  have y : c * P.base.space.len - η ≤ _ := q.lower.trans x
  linarith only [y, mul_le_mul_of_nonneg_left (abs_le.1 ((p.tight ∅ (by simp)).close (σ.rings ∅).tame).len).2 c.coe_nonneg, z, mul_nonneg c.coe_nonneg z]

set_option maxHeartbeats 400000 in
theorem Wild.fits (h : σ.Wild P w) (b : R.Bounded C) (p : σ.Simple R η c C n P) (q : ∀ m < n, ∀ ⦃Z⦄ (z : (P.move (σ.J m)).Between Z), σ.Simple R η c C n z.quot) :
    h.cube.Fits n (3 * (1 + C + c) * η) c C R := by
  have z := p.frame.nonneg
  have pos := And.intro (mul_nonneg C.coe_nonneg z) (mul_nonneg c.coe_nonneg z)
  have close {s} (l) := (p.tight s l).close (σ.rings s).tame
  have le (m) : (P.move (σ.J m)).pair σ.tame ≤ h.cube.pair {m} := σ.pair_le (Finset.mem_singleton_self m)
  have e (m) : (fun a => h.cube.ω (L.arr m a)) = fun a => P.φ (σ.x (L.arr m a)) := funext fun a => by simp only [cube, ite_eq_right (L.not_wild m a), add_zero]
  have hom (m) : ((P.move (σ.J m)).ops σ.tame σ.arrow).IsHom (h.cube.pencil m) .univ (incl (le m)) := fun a _ x => by
    have e : h.cube.ω (L.arr m a) = (P.move (σ.J m)).φ (σ.arrow a) := (congrFun (e m) a).trans (congrArg P.φ (σ.arr m a))
    exact (incl_act (le m) (Lat.mem_ring _ _ (σ.acts a)) (e ▸ h.cube.mem (by simp)) x).trans (congrArg ((h.cube.pair {m}).act · _) e.symm)
  refine ⟨b.le, b.zero, fun {s t} l k => ((close (l.trans k)).near (close k) (h.cube.pair.mono l)).imp (·.trans (by linarith)) (·.trans (by linarith)),
    fun m lt U u W k sub => ?_, fun s l m i => ?_⟩; swap
  · rw [e, show h.cube.pair s = P.pair (σ.rings s).tame from rfl]
    exact ⟨(p.firmOps s l m i).weaken C.coe_nonneg z le_rfl (by linarith), p.le_len l i (q m (Finset.mem_range.1 (l i)) (Lat.between_lo _))⟩
  have first := (close (s := ∅) (by simp)).le
  have between : (P.move (σ.J m)).Between (P.hi ⊓ (h.cube.pair ∅).preimage U) := by
    refine ⟨le_inf P.le fun v i => ⟨⟨v, first.1 (P.le i)⟩, (congrArg (· ∈ U) ((cls_eq_zero _).2 (first.2 i))).mpr (zero_mem _), rfl⟩, inf_le_left, ?_⟩
    rintro c y i _ ⟨hi, v, mem, rfl⟩
    have own : P.φ (move (σ.J m) y) ∈ h.cube.own m := by
      refine ⟨fun s no => σ.local_mem (Λ.copy _ i) (lies_range ..) fun j k => σ.apart (by grind), fun g t => ?_, fun k lt x late => ?_⟩
      · refine (((lies_range ..).apart (σ.off t) disjoint_compl_right).commute.map P.φ).add_right ?_
        split_ifs
        exacts [(h.commute g (lies_range ..) (σ.aside m)).symm, .zero_right _]
      · exact ((lies_range ..).apart late.2 (disjoint_compl_right.mono_left (subset_biUnion_of_mem (u := (range <| σ.J ·)) (s := Iio k) lt))).commute.map P.φ
    exact ⟨P.between_hi.stable (Λ.copy _ i) _ hi, _, (congrArg (· ∈ U) (act_cls (own.1 ∅ (by simp)) v)).mp (u ⟨_, own⟩ _ mem), rfl⟩
  have l : (P.move (σ.J m)).pair σ.tame ≤ between.quot.pair σ.tame := ⟨le_rfl, word_mono le_rfl between.lo⟩
  refine (R.len_quot_le (Z := between.quot.ops σ.tame σ.arrow) (p := incl l) (fun a _ => incl_act l (Lat.mem_ring _ _ (σ.acts a)) (between.quot.mem_ring _ (σ.acts a)))
    (incl_surjective l le_sup_left) (hom m) k).trans ?_
  have size : between.quot.base.space.len ≤ (h.cube.pair ∅).space.len - (h.cube.pair ∅).space.dim U := by
    refine (congrArg ENNReal.toReal ((Gauge.self_inf ..).trans ((h.cube.pair ∅).length_image first.1 U).symm)).trans_le ((real_eq_dim ..).trans_le ?_)
    exact sub_le_sub_right (Mod.dim_le ..) _
  have small : (length P.V).real ((incl l).ker.map (incl (le m))) W ≤ η := by
    refine ENNReal.toReal_le_of_le_ofReal z <| (Gauge.mono_left _ (X' := (h.cube.pair {m}).image (between.quot.pair σ.tame).lo) ?_).trans <|
      (length_image _ ((word_mono le_rfl between.hi).trans (le m).1) W).trans_le ((Gauge.anti_right _ (sup_le ?_ ?_)).trans ((q m lt (Lat.between_lo _)).frame.coker (Z := _ ⊓ _) ⟨between.1, between.2, between.3⟩))
    · exact Submodule.map_le_iff_le_comap.2 ((cls_surjective _).forall.2 fun v i => ⟨⟨v, (le m).1 v.2⟩, (between.quot.pair σ.tame).cls_eq_zero.1 i, rfl⟩)
    · rintro _ ⟨-, v, i, rfl⟩; exact ⟨⟨v, _⟩, sub i, rfl⟩
    · exact (le m).2.trans ((h.cube.pair {m}).le_preimage (word_mono le_rfl P.le) W)
  refine (add_le_add (q m lt between).le (mul_le_mul_of_nonneg_left (add_le_add (show codim (incl (le m)) ≤ 2 * η from (p.near (s := {m}) (by simpa) (Finset.mem_singleton_self m) (q m lt (Lat.between_lo _))).2) small) R.C.coe_nonneg)).trans ?_
  grw [size, b.le]
  linarith

theorem _root_.FormsAsCovers.Summit.Far.Words.Cube.exists_len (pos : 0 < (c : ℝ)) (C : NNReal) (k n : ℕ) : ∃ E : NNReal, ∀ ⦃G Λ A B N : Type⦄ ⦃V : Values⦄ [AddCommGroup N] [Module V.R N]
    ⦃L : Layout G A B⦄ ⦃R η⦄ ⦃X : Cube Λ N V L⦄, X.Fits (k + n) η c C R →
      |R.type L.levels (.range' k n) (X.word (.Ico k (k + n))) (.image 1) - c ^ n * (X.pair (.Ico k (k + n))).space.len| ≤ E * η := by
  obtain ⟨E, near⟩ := Rule.exists_peels pos (2 * C) n
  refine ⟨2 * E * (((k + n : ℕ) + 1) * (1 + C + c)) + c ^ n, fun G Λ A B N V _ _ L R η X h => ?_⟩
  have z := h.nonneg
  have := R.abs_le_of_near (k := []) X.valid_sum X.valid_sum (by positivity) (near k h.tower.bound le_rfl h.peels) (by positivity)
    (mul_mem (Orders.of_mem (S := L.levels.plain (k + n)) (a := .low (k + n)) fun _ _ => rfl) (one_mem _))
  rw [← (X.whole (k.le_add_right n) rfl).rank_word R X.valid_sum (h.tower.arrows _) (fun _ _ => rfl) (one_mem _),
    ← (X.whole le_rfl (Finset.Ico_self _).symm).rank_word R X.valid_sum (h.tower.arrows _) (fun _ _ => rfl) (one_mem _), Rule.type, Ops.type_one, abs_le] at this
  obtain ⟨a, b⟩ := h.near (Finset.empty_subset (.Ico k (k + n))) (by simp +contextual [Finset.subset_iff])
  generalize incl (X.pair.mono (Finset.empty_subset (.Ico k (k + n)))) = f at a b
  have p := pow_pos pos n
  push_cast at this ⊢
  exact abs_le.2 ⟨by nlinarith [this.1, codim_eq f, (X.pair ∅).space.dim_nonneg f.ker], by nlinarith [this.2, codim_eq f, codim_nonneg f]⟩

variable (σ) in
structure Cut (k n : ℕ) (S T : Set G) : Prop where
  early : ∀ g ∈ S, ∀ m ≥ k, L.tag m g = 1
  late : T ⊆ L.plain k
  arr : L.arrows (.range' k n) ⊆ T
  sites : ∃ (E : Site ↪ Site) (Q : Set Site), Disjoint σ.shared (range E) ∧ (∀ m < k, Disjoint (range (σ.J m)) (range E)) ∧ (∀ g ∈ S, Lies (range E)ᶜ (σ.x g)) ∧
    (∀ g ∈ T, move E (σ.x g) = σ.x g ∧ Lies (range E) (σ.x g)) ∧ ¬(even ⁻¹' Q)ᶜ.Countable ∧ Disjoint ((Finset.Ico k (k + n)).sup σ.S) Q ∧ (∀ t ∉ Q, E t = t) ∧
    ∀ a ∈ (Finset.Ico k (k + n)).sup σ.ring, Lies Qᶜ a → ∃ g ∈ T, L.Within (.Ico k (k + n)) g ∧ σ.x g = a

variable (σ) in
def restrictedSymbolValue (s : Finset ℕ) (T : Set G) : Words.Sym G Φ → Φ | .op g => if g ∈ T ∧ L.Within s g then σ.x g else 0 | _ => 0

theorem Wild.indicator_cube_op_eq (h : σ.Wild P w) (s) {T} (zero : ∀ g ∈ T, w g = 0) : (Sym.op '' T).indicator (h.cube.op s) = fun g => P.φ (σ.restrictedSymbolValue s T g) := funext fun g => by
  obtain g | _ | _ | _ := g <;> try simp [restrictedSymbolValue]
  by_cases i : g ∈ T <;> by_cases j : L.Within s g <;> simp [i, j, Cube.op, Wild.cube, zero]

theorem ops_tame_eq (s T) : P.ops (σ.rings s).tame (σ.restrictedSymbolValue s T) = ((σ.wild_zero (P := P)).cube.word s).mask (.op '' T) := congrArg (Ops.mk _) <| funext fun g =>
  (congrArg (P.pair (σ.rings s).tame).act (congrFun ((σ.wild_zero (P := P)).indicator_cube_op_eq s (T := T) fun _ _ => rfl) g)).symm.trans (congrFun (indicator_comp_of_zero act_zero) g).symm

structure _root_.FormsAsCovers.Summit.Far.Words.Lat.Closed (𝓕 : Filter (Lat Λ)) : Prop where
  move (J : Site ↪ Site) : Filter.Tendsto (Lat.move · J) 𝓕 𝓕
  quot {p : Lat Λ → Prop} : (∀ᶠ P in 𝓕, p P) → ∀ᶠ P in 𝓕, ∀ ⦃Z⦄ (z : P.Between Z), p z.quot
  ext {p : Lat Λ → Prop} : (∀ᶠ P in 𝓕, p P) → ∀ᶠ P in 𝓕, ∀ E : Ext P.N P.V, p E.lat

set_option maxHeartbeats 800000 in
theorem exists_holds (pos : 0 < (c : ℝ)) (C : NNReal) (k n : ℕ) : ∃ E : NNReal, ∀ ⦃K Φ G Arr B : Type⦄ [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] ⦃Λ : Degrees K Φ⦄
    ⦃L : Layout G Arr B⦄ ⦃σ : Setup Λ L⦄ ⦃R : Rule Arr B⦄ ⦃𝓕 S T⦄ ⦃y : FreeRing (Words.Sym G Φ)⦄ ⦃η δ : ℝ⦄, R.Bounded C → Lat.Closed 𝓕 → σ.Cut k n S T → E * η ≤ δ → (∀ᶠ P in 𝓕, σ.Simple R η c C (k + n) P) →
    (∀ᶠ P in 𝓕, ∀ y' ∈ ({0, y} : Set _), ∀ ⦃Z⦄ (z : P.Between Z),
      letI q (P : Lat Λ) := R.gauge L.levels (.range' k n) y' (P.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) T)); q z.sub + q z.quot ≤ q P + η) →
    ∀ᶠ P in 𝓕, ∀ ⦃w⦄ (h : σ.Wild P w), (∀ g ∈ T, w g = 0) → ∃ f : h.cube.Fits (k + n) δ c C R, f.tower.Holds c (2 * C) k n (.op '' S) (.op '' T) y := by
  obtain ⟨E, len⟩ := Cube.exists_len pos C k n
  refine ⟨(E + 1) * (3 * (1 + C + c)), fun K Φ G Arr B _ _ _ _ Λ L σ R 𝓕 S T y η δ b closed cut le simple adds => ?_⟩
  obtain ⟨J, Q, shared, before, early, late, large, d, fix, gen⟩ := cut.sites
  have ready := simple.and ((finite_Iio (k + n)).eventually_all.2 fun m _ => (closed.move (σ.J m)).eventually (closed.quot simple))
  filter_upwards [ready, (closed.move J).eventually (closed.ext (closed.quot (ready.and adds)))] with P p q w h zero
  have z := p.1.frame.nonneg
  push_cast at le
  obtain ⟨l₁, l₂, l₃⟩ : 3 * (1 + C + c) * η ≤ δ ∧ E * (3 * (1 + C + c) * η) ≤ δ ∧ η ≤ δ := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [show 0 ≤ E * (3 * (1 + C + c) * η) by positivity, show 0 ≤ (C + c) * η by positivity]
  have f := (h.fits b p.1 p.2).weaken l₁
  have l₄ : δ ≤ ((k + n : ℕ) + 1) * (1 + C + c) * δ := le_mul_of_one_le_left f.nonneg (one_le_mul_of_one_le_of_one_le (by simp; positivity) (by simp [add_assoc]; positivity))
  set s := Finset.Ico k (k + n)
  refine ⟨f, f.holds cut.early cut.late cut.arr (fun g i g' j => ?_) ?_⟩
  · simp only [Wild.cube, zero g' j, ite_self, add_zero]
    refine (((early g i).apart (late g' j).2 disjoint_compl_left).commute.map P.φ).add_left ?_
    split_ifs
    exacts [h.commute g (late g' j).2 shared, .zero_left _]
  have := (P.move J).alwaysSettles (L := L.levels) (R := R) (η := ((k + n : ℕ) + 1) * (1 + C + c) * δ) (c := c ^ n) (l := .range' k n) (y := y) (σ.rings s) (x := σ.restrictedSymbolValue s T)
    (b := fun x : h.cube.fresh k S => h.cube.β x) ?_ ?_ large d ?_ ?_ fun E => ⟨((q E (Lat.between_lo _)).1.1.tight s ?_).weaken (l₃.trans l₄), fun Z z y' m => ?_⟩
  · have same {S A} (r : Λ.IsRing S A) (d : Disjoint S Q) : (P.move J).pair r.tame = P.pair r.tame := by
      have e {Z} (z : P.Between Z) : (P.move J).span A Z = P.span A Z := by
        rw [z.span_eq r large d, Lat.Between.span_eq (P := P.move J) ⟨z.lo, z.hi, fun m => z.stable (Λ.copy _ m)⟩ r large d]
        exact congrArg _ (biSup_congr fun x m => congrArg (Z.map <| P.φ ·) (move_eq_self J m.2 fix))
      exact Pair.eq_of (e P.between_hi) (e P.between_lo)
    have key {Q₀ Q₁ Q₀' Q₁' : Pair P.N P.V} {l l' ω ω'} {b : h.cube.fresh k S → _} {η} (e : Q₀ = Q₀') (e' : Q₁ = Q₁') (eq : ω = ω') :
      R.SettlesInEveryEmbedding L.levels (.range' k n) y η (c ^ n) (Q₀.ops b) (Q₁.ops ω) (incl l) → R.SettlesInEveryEmbedding L.levels (.range' k n) y η (c ^ n) (Q₀'.ops b) (Q₁'.ops ω') (incl l') := by
      subst e e' eq; exact id
    refine key (same isRing_bot (empty_disjoint _)) (same (σ.rings s) d) (.trans (funext fun g => congrArg P.φ ?_) (h.indicator_cube_op_eq s zero).symm) this
    obtain g | _ | _ | _ := g <;> simp only [restrictedSymbolValue, map_zero]
    split_ifs with i
    exacts [(late g i.1).1, map_zero _]
  · rintro (g | _ | _ | _) <;> simp only [restrictedSymbolValue] <;> try exact .inl (zero_mem _)
    split_ifs with i
    exacts [σ.mem i.2, .inl (zero_mem _)]
  · rintro m (g | _ | _ | _) ne a <;> simp only [restrictedSymbolValue, Layout.levels_arr, Commute.zero_left]
    split_ifs <;> simp [σ.comm m g ne a]
  · exact fun a m l => let ⟨g, i, j, e⟩ := gen a m l; ⟨.op g, by simp [restrictedSymbolValue, i, j, e]⟩
  · refine fun c y m => ⟨⟨move J y, ⟨⟨c, Λ.copy _ m⟩, (lies_range ..).mono (disjoint_iUnion₂_left.2 before).subset_compl_left⟩, fun g i => ?_⟩, rfl⟩
    refine (((lies_range ..).apart (early g i) disjoint_compl_right).commute.map P.φ).add_right ?_
    split_ifs
    exacts [(h.commute g (lies_range ..) shared).symm, .zero_right _]
  · simp +contextual [s, Finset.subset_iff]
  refine ⟨fun _ z' => ((q E z).2 y' m z').trans (add_le_add_right (l₃.trans l₄) _), le_trans (le_of_eq ?_) ((len (σ.wild_zero.fits b (q E z).1.1 (q E z).1.2)).trans (l₂.trans l₄))⟩
  rw [σ.ops_tame_eq, R.gauge_zero ((Cube.valid_word _ _).mask _), R.type_mask (Cube.valid_word _ _) fun _ ⟨m, i, a, e⟩ => ⟨_, cut.arr ⟨m, i, a, rfl⟩, e⟩, System.subst_image, map_one]
  rfl

end Setup

end FormsAsCovers.Summit.Far.Words
