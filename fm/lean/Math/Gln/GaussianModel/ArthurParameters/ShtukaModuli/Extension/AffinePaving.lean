import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.BallRanks
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Etale
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Proper

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
  [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {i j : ℕ}

def word (v : C.AffWeyl) : List C.Node := v.exists_reduced.choose

theorem length_word (v : C.AffWeyl) : (word v).length = v.length := v.exists_reduced.choose_spec.2

theorem path_congr {e e' : ℕ → Bool} (h : ∀ i < j, e i = e' i) : path w e j = path w e' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.forall_lt_succ_right] at h; rw [path, path, ih h.1, h.2]

theorem path_word (v : C.AffWeyl) : path (word v) (fun _ => true) (word v).length = v := by
  have (u : List C.Node) (j) : path u (fun _ => true) j = ((u.take j).map Node.refl).prod := by
    induction j with
    | zero => rfl
    | succ j ih => rw [path, ih, List.take_add_one]; cases u[j]? <;> simp
  rw [this, List.take_length]; exact v.exists_reduced.choose_spec.1

theorem Tour.closed_of (t : Tour R 𝔖) {u m} (h : ∀ j ≤ w.length, Like G (G.chamber (u ++ w) m (u.length + j)) (t.ch j)) : Over G 𝔊 u w m :=
  (((h _ le_rfl).map _).congr (h 0 (Nat.zero_le _))).2 t.closed

theorem Tour.exists_reduced (t : Tour 𝔊.k 𝔖) {v} (e : t.pos 0 = v) :
    ∃ m, ∀ j ≤ w.length, Like G (G.chamber (word v ++ w) m ((word v).length + j)) (t.ch j) := by
  obtain ⟨y, like⟩ := exists_schubert (e := fun _ => true) (g := t.ch 0) (G.inCell_chart (word v) (fun _ => true) (c := 0) (by simp) le_rfl)
    (by rw [path_word, ← e]; exact G.inCell_pos _ (G.chamber_mem _ _ _)) le_rfl (by simp only [chart, SL2.mul_apply]; simp) (by simp)
  generalize chart _ y = a at like
  generalize word v = u at like ⊢
  obtain ⟨b, -, -, h⟩ := exists_follow (G := G) (u := w) (j := 0) (m := fun i => t.m (t.u.length + i)) (m₀ := 1) (g := (G.last u a)⁻¹ * t.ch 0) (fun _ => True)
    (by simp) (by simpa [Like] using like) (Nat.zero_le _) le_rfl fun _ _ b _ => ⟨b, trivial, mul_comm ..⟩
  refine ⟨fun i => if i < u.length then a i else b (i - u.length), fun j l => ?_⟩
  rw [chamber_append, last, G.chamber_congr (w := u) (m' := a) fun _ l => ⟨rfl, ite_eq_left l⟩]
  simpa [ch, chamber_append, chamber_append_left, Like, mul_assoc] using h j j.zero_le l

variable (𝔖) in
@[ext] structure Cell where
  v : C.AffWeyl
  le : v.length ≤ 2 * 𝔖.radius
  e : ℕ → Bool
  tail : ∀ j ≥ (word v).length + w.length, e j = true
  first : path (word v ++ w) e (word v).length = v
  last : path (word v ++ w) e ((word v).length + w.length) = v
  F : Finset (Fin w.length)
  free : ∀ j ∈ F, IsFree (word v ++ w) e ((word v).length + j)

namespace Cell
variable (A : Cell 𝔖)

abbrev len : ℕ := (word A.v).length

theorem reduced : (path (word A.v ++ w) A.e A.len).length = A.len := by rw [A.first, len, length_word]

theorem eq {A B : Cell 𝔖} (v : A.v = B.v) (e : ∀ j : Fin w.length, A.e (A.len + j) = B.e (B.len + j)) (F : A.F = B.F) : A = B := by
  have len : A.len = B.len := by simp only [len, v]
  refine Cell.ext v (funext fun j => ?_) F
  obtain l | l := lt_or_ge j A.len
  · rw [(of_reduced A.reduced (by simp) l).1, (of_reduced B.reduced (by simp) (len ▸ l)).1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain l | l := lt_or_ge j w.length
  · rw [e ⟨j, l⟩, len]
  · rw [A.tail _ (by simpa), len, B.tail _ (by simpa)]

instance instFinite : Finite (Cell 𝔖) :=
  have := (AffWeyl.finite_length_le (C := C) (2 * 𝔖.radius)).to_subtype
  .of_injective (fun A => ((⟨A.v, A.le⟩ : {v : C.AffWeyl | v.length ≤ 2 * 𝔖.radius}), fun j : Fin w.length => A.e (A.len + j), A.F))
    fun _ _ h => eq congr(($h).1.1) (congrFun congr(($h).2.1)) congr(($h).2.2)

abbrev Var : Type := Fin A.len ⊕ A.F

def index : A.Var → ℕ := Sum.elim (·.1) (A.len + ·.1.1)

variable (c : A.Var → R)

def coord : ℕ → R := Function.extend A.index c 0

@[simp] theorem coord_index (i) : A.coord c (A.index i) = c i :=
  Function.Injective.extend_apply (by rintro (i | i) (j | j) <;> simp [index, Fin.val_inj] <;> omega) ..

theorem coord_eq_zero (h : ¬∃ i, A.index i = j) : A.coord c j = 0 := Function.extend_apply' _ _ _ h

theorem isFree (i) : IsFree (word A.v ++ w) A.e (A.index i) := i.rec (fun i => (of_reduced A.reduced (by simp) i.2).2) fun i => A.free i i.2

theorem coord_fixed (h : ¬IsFree (word A.v ++ w) A.e j) : A.coord c j = 0 := A.coord_eq_zero c fun ⟨i, e⟩ => h (e ▸ A.isFree i)

def gal : Gal R := chart A.e (A.coord c)

theorem map_gal (f : R →+* S) : (A.gal c).map f = A.gal (f ∘ c) := (map_chart ..).trans <| congrArg _ <| funext fun j => by
  obtain ⟨i, rfl⟩ | h := em (∃ i, A.index i = j)
  exacts [by simp, by simp [A.coord_eq_zero _ h]]

theorem retracts (c : A.Var → 𝔊.k) : G.Retracts (word A.v ++ w) A.e (A.gal c) := G.retracts_chart _ _ fun _ _ => A.coord_fixed c

theorem exists_eqn : ∃ y : ℕ → MvPolynomial A.Var 𝔊.k, ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] (c : _ → R), Over G 𝔊 (word A.v) w (A.gal c) ↔
    Like G (G.chamber (word A.v ++ w) (chart A.e fun i => (y i).aeval c ^ 𝔊.q) A.len) (G.chamber (word A.v ++ w) (A.gal c) A.len) := by
  have cell {j} := G.inCell_chart (word A.v ++ w) A.e (j := j) fun _ _ => A.coord_fixed (MvPolynomial.X (R := 𝔊.k))
  refine (exists_schubert (e := A.e) (cell (j := A.len) (by simp)) (A.last.trans A.first.symm ▸ cell (j := A.len + w.length) (by simp)) (by simp)
    (fun i l => by simp only [chart, SL2.mul_apply]; simp [(of_reduced A.reduced (by simp) l).1]) fun i l => (of_reduced A.reduced (by simp) l).1).imp
    fun y h R _ _ c => (Like.congr ?_ .refl).symm
  replace h := h.map (MvPolynomial.aeval (R := 𝔊.k) c).toRingHom
  rw [map_chamber, map_chamber, ← gal, map_gal] at h
  replace h := h.map (frob 𝔊)
  rw [map_chamber, map_chart, map_chart] at h
  simpa only [Function.comp_def, frob_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] using h

def eqn (i : Fin A.len) : MvPolynomial A.Var 𝔊.k := A.exists_eqn.choose i

variable {c}

def tour (h : Solves 𝔊.q A.eqn c) : Tour R 𝔖 := ⟨word A.v, length_word A.v ▸ A.le, A.gal c, (A.exists_eqn.choose_spec R c).2 <| by
  refine (congrArg (Like G · _) (G.chamber_congr fun i l => ⟨rfl, ?_⟩)).mpr .refl
  exact congrArg (_ * SL2.lower ·) ((A.coord_index c (.inl ⟨i, l⟩)).trans (h _)).symm⟩

theorem solves {c : _ → 𝔊.k} (h : Over G 𝔊 (word A.v) w (A.gal c)) : Solves 𝔊.q A.eqn c := fun i =>
  ((chart_inj (by simp) (same_of_end A.reduced (by simp) (fun j l => pos_chart (l.trans (by simp)) fun i h =>
    ⟨rfl, absurd (of_reduced A.reduced (by simp) (h.trans_le l)).2⟩) (fun j l => A.retracts c j (l.trans (by simp))) ((A.exists_eqn.choose_spec _ c).1 h)) i i.2).trans
    (A.coord_index c (.inl i))).symm

theorem tour_inj {c c' : _ → 𝔊.k} {h : Solves 𝔊.q A.eqn c} {h' : Solves 𝔊.q A.eqn c'} (e : (A.tour h).Equiv (A.tour h')) : c = c' := funext fun i => by
  rw [← A.coord_index c, ← A.coord_index c']
  refine chart_inj (G := G) (e := A.e) le_rfl (fun j l => ?_) _ (A.isFree i).1
  obtain low | high := le_total j A.len
  · exact same_of_end A.reduced (by simp) (fun j l => A.retracts c j (l.trans (by simp))) (fun j l => A.retracts c' j (l.trans (by simp))) (e 0 (Nat.zero_le _)) j low
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le high
    exact e j (by simpa using l)

def span : Finset (Fin w.length) := {j | A.e (A.len + j) ∨ j ∈ A.F}

theorem moving_subset (h : Solves 𝔊.q A.eqn c) : (A.tour h).moving ⊆ A.span := fun j m => by_contra fun ne => Tour.mem_moving'.1 m <| by
  simp [span] at ne
  have := A.coord_eq_zero c (j := A.len + j) (by rintro ⟨i | i, e⟩ <;> simp [index] at e; omega; exact ne.2 (Fin.ext e ▸ i.2))
  simp [tour, gal, chart, ne.1, this]

def Has (t : Tour 𝔊.k 𝔖) : Prop := ∃ (c : _) (h : Solves 𝔊.q A.eqn c), (A.tour h).Equiv t

namespace Has
variable {A} {B : Cell 𝔖} {t t' : Tour 𝔊.k 𝔖} (h : A.Has t)
include h

theorem equiv (e : t.Equiv t') : A.Has t' := have ⟨c, h, p⟩ := h; ⟨c, h, p.trans e⟩
theorem pos (l : j ≤ w.length) : t.pos j = path (word A.v ++ w) A.e (A.len + j) := have ⟨c, _, p⟩ := h; (p.pos j l).symm.trans (A.retracts c (A.len + j) (by simpa))
theorem rank (h' : A.Has t') : t.rank = t'.rank := Tour.ballRank_congr fun _ l => (h.pos l).trans (h'.pos l).symm
theorem free (h' : A.Has t') : t.free = t'.free := by ext j; rw [Tour.mem_free, Tour.mem_free, h.pos j.2, h'.pos j.2]
theorem moving : t.moving ⊆ A.span := have ⟨_, h, p⟩ := h; p.moving ▸ A.moving_subset h

theorem bit (j : Fin w.length) : A.e (A.len + j) ↔ t.pos (j + 1) ≠ t.pos j := by
  rw [h.pos j.2, h.pos j.2.le, Nat.add_succ, path_succ _ _ (by simp)]
  cases A.e _ <;> simp [← AffWeyl.length_eq_zero]

theorem unique (h' : B.Has t) (e : A.F = B.F) : A = B :=
  eq (((h.pos (Nat.zero_le _)).trans A.first).symm.trans ((h'.pos (Nat.zero_le _)).trans B.first)) (fun j => Bool.eq_iff_iff.2 ((h.bit j).trans (h'.bit j).symm)) e

theorem span : A.span ⊆ t.moving ∪ A.F := fun j m =>
  Finset.mem_union.2 ((Finset.mem_filter.1 m).2.imp_left fun b => not_imp_comm.1 Tour.pos_stay ((h.bit j).1 b))

end Has

theorem _root_.ArthurParameters.Carrier.Extend.Tour.exists_cell (t : Tour 𝔊.k 𝔖) {F} (ge : t.free ∩ t.moving ⊆ F) (le : F ⊆ t.free) : ∃ A : Cell 𝔖, A.F = F ∧ A.Has t := by
  obtain ⟨v, hv⟩ : ∃ v, t.pos 0 = v := ⟨_, rfl⟩
  obtain ⟨m, like⟩ := t.exists_reduced hv
  obtain ⟨e, tail, ret⟩ : ∃ e : ℕ → Bool, (∀ j ≥ (word v).length + w.length, e j) ∧ G.Retracts (word v ++ w) e m :=
    have ⟨e, h⟩ := G.exists_retracts (word v ++ w) m
    ⟨fun j => if j < (word v ++ w).length then e j else true, fun j l => ite_eq_right (by simpa), fun j l => (h j l).trans (path_congr fun i h => (ite_eq_left (h.trans_le l)).symm)⟩
  have pos (j) (l : j ≤ w.length) : path (word v ++ w) e ((word v).length + j) = t.pos j := (ret _ (by simpa)).symm.trans (like j l).pos
  have free (j : Fin w.length) : IsFree (word v ++ w) e ((word v).length + j) ↔ j ∈ t.free := by simp [IsFree, Tour.mem_free, add_assoc, pos (j + 1) j.2]
  obtain ⟨c, zero, same⟩ := (G.retracts_iff _ _).1 ret
  replace like (j l) := Like.trans (same ((word v).length + j) (by simpa using l)) (like j l)
  let A : Cell 𝔖 := ⟨v, hv ▸ t.length_le.trans t.le, e, tail, (pos 0 (Nat.zero_le _)).trans hv, (pos _ le_rfl).trans (t.pos_last.trans hv), F, fun j m => (free j).2 (le m)⟩
  have this (j) (l : j < (word v ++ w).length) : A.coord (c ∘ A.index) j = c j := by
    obtain ⟨i, rfl⟩ | h := em (∃ i, A.index i = j)
    · simp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun l : j < (word v).length => h ⟨.inl ⟨j, l⟩, rfl⟩)
    lift j to Fin w.length using by simpa using l
    refine (A.coord_eq_zero _ h).trans (.symm (by_contra fun ne => h ⟨.inr ⟨j, ge (Finset.mem_inter.2 ⟨(free j).1 (not_imp_comm.1 (zero _ l) ne), ?_⟩)⟩, rfl⟩))
    refine Tour.mem_moving.2 (((like j j.2.le).congr (like _ j.2)).not.1 ((G.stays_iff l).not.2 ?_))
    simp only [chart, SL2.mul_apply]; cases e _ <;> simp [ne]
  replace like (j) (l : j ≤ w.length) : Like G (G.chamber (word v ++ w) (A.gal (c ∘ A.index)) ((word v).length + j)) (t.ch j) := by
    rw [G.chamber_congr (m := A.gal (c ∘ A.index)) (m' := chart e c) fun i h => ⟨rfl, congrArg (_ * SL2.lower ·) (this i (by simp; omega))⟩]; exact like j l
  exact ⟨A, rfl, _, A.solves (t.closed_of like), like⟩

abbrev Sheet := Extend.Sheet 𝔊.q A.eqn

variable (W : A.Sheet)

def family : Tour W.R 𝔖 := A.tour W.solves

theorem map_family (a : W.R →ₐ[𝔊.k] R) : ∃ h : Solves 𝔊.q A.eqn (a ∘ W.c), (A.family W).map a = A.tour h :=
  ⟨fun i => (congrArg a (W.solves i)).trans (by rw [map_pow, MvPolynomial.comp_aeval_apply]; rfl), by simp only [family, Tour.map, tour, map_gal]; rfl⟩

theorem has_family (a) : A.Has ((A.family W).map a) := have ⟨h, e⟩ := A.map_family W a; ⟨_, h, fun _ _ => e ▸ .refl⟩

theorem family_inj {W W' : A.Sheet} {a : W.R →ₐ[𝔊.k] 𝔊.k} {a'} (e : ((A.family W).map a).Equiv ((A.family W').map a')) : a ∘ W.c = a' ∘ W'.c := by
  rw [(A.map_family W a).2, (A.map_family W' a').2] at e; exact A.tour_inj e

theorem exists_sheets : ∃ (J : Type) (_ : Finite J) (W : J → A.Sheet), ∀ t, A.Has t → ∃! j, ∃ a, ((A.family (W j)).map a).Equiv t := by
  obtain ⟨J, _, W, H⟩ := Extend.exists_sheets 𝔊.q A.eqn (by
    have := 𝔊.F₀.one_lt_q
    rw [Ground.q]; rw [𝔊.F₀.q_eq] at this ⊢
    simp [CharP.cast_eq_zero 𝔊.k 𝔊.p, show 𝔊.F₀.f ≠ 0 from fun e => by simp [e] at this])
  refine ⟨J, ‹_›, W, fun t ⟨c, h, e⟩ => (existsUnique_congr fun j => exists_congr fun a => ?_).1 (H c h)⟩
  rw [(A.map_family _ a).2]
  exact ⟨by rintro rfl; exact e, fun p => A.tour_inj (p.trans e.symm)⟩

variable {A} in
theorem Has.rank_lt {t} (h : A.Has t) {m : Gal 𝔊.k} {le closed} (free : IsFree (word A.v ++ w) A.e j)
    (pos : ∀ i ≤ j + 1, G.pos (loop _) (G.chamber (word A.v ++ w) m i) = path (word A.v ++ w) (Function.update A.e j !A.e j) i) :
    (⟨word A.v, le, m, closed⟩ : Tour _ 𝔖).rank < t.rank := by
  have old (i) (l : i ≤ j) : path (word A.v ++ w) (Function.update A.e j !A.e j) i = path (word A.v ++ w) A.e i :=
    path_congr fun _ _ => Function.update_of_ne (by omega) ..
  have step := pos _ le_rfl
  obtain ⟨lt, free⟩ := free
  rw [path_succ _ _ lt, old _ le_rfl, Function.update_self] at step
  obtain l | l := lt_or_ge j A.len
  · obtain ⟨e, ret⟩ := G.exists_retracts (word A.v ++ w) m
    have := length_path (word A.v ++ w) e (i := j + 1) l
    rw [← ret _ lt, ← ret _ (by simp), step, (of_reduced A.reduced (by simp) l).1] at this
    refine Tour.rank_lt (Nat.zero_le _) ?_
    rw [Tour.score, Tour.score, h.pos (Nat.zero_le _), add_zero, A.reduced]
    have := length_path_le (word A.v ++ w) A.e j
    simp [Tour.pos, Tour.ch, len] at *; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  replace l : j < w.length := by simpa using lt
  have fixed : ⟨j, l⟩ ∉ (⟨word A.v, le, m, closed⟩ : Tour _ 𝔖).free := Tour.mem_free.not_left.2 <| by
    rw [path_succ _ _ lt] at free
    refine (congrArg (fun v : C.AffWeyl => (v • w[j].aff).Pos) step).mpr ?_
    revert free; cases A.e _ <;> simp [mul_smul]
  refine Tour.rank_lt l ?_
  rw [Tour.score, Tour.score, Tour.ballRank_congr (t := ⟨word A.v, le, m, closed⟩) (t' := t)
    fun i _ => (pos (A.len + i) (by omega)).trans ((old _ (by omega)).trans (h.pos (by omega)).symm),
    ite_eq_right fun ⟨_, m⟩ => fixed m, ite_eq_left ⟨l, Tour.mem_free.2 (by simpa [h.pos (j := j + 1) l, add_assoc] using free)⟩]
  omega

variable {Ω : Type} [Field Ω] [Algebra 𝔊.k Ω] (α : W.R →ₐ[𝔊.k] Ω) (V : ValuationSubring Ω)

structure Limit where
  (B D : Subalgebra 𝔊.k Ω)
  [finite : Algebra.FiniteType 𝔊.k B]
  [finite' : Algebra.FiniteType 𝔊.k D]
  left : W.R →ₐ[𝔊.k] D
  right : B →ₐ[𝔊.k] D
  left_eq : D.val.comp left = α
  right_eq : D.val.comp right = B.val
  integral (b) : B.val b ∈ V
  tour : Tour B 𝔖
  equiv : (tour.map right).Equiv ((A.family W).map left)
  lower {a t} : Special B.val V a → A.Has t → (tour.map a).rank < t.rank

attribute [instance] Limit.finite Limit.finite'

variable {W α V}

set_option maxHeartbeats 800000 in
theorem nonempty_limit (const : ∀ c, algebraMap 𝔊.k Ω c ∈ V) (pole : ¬∀ r, α r ∈ V) : Nonempty (A.Limit W α V) := by
  classical
  let O : Subalgebra 𝔊.k Ω := ⟨V.toSubsemiring, const⟩
  obtain ⟨j, pole, pre⟩ : ∃ j, A.coord (α ∘ W.c) j ∉ V ∧ ∀ i < j, A.coord (α ∘ W.c) i ∈ V := by
    have : ∃ j, A.coord (α ∘ W.c) j ∉ V := not_forall.1 fun h => pole fun r =>
      Algebra.adjoin_le (S := O.comap α) (Set.range_subset_iff.2 fun i => (congrArg (· ∈ V) (A.coord_index _ i)).mp (h _)) (W.generates.ge trivial)
    exact ⟨_, Nat.find_spec this, fun i l => not_not.1 (Nat.find_min this l)⟩
  have free : IsFree (word A.v ++ w) A.e j := by_contra fun h => pole (A.coord_fixed (α ∘ W.c) h ▸ zero_mem _)
  obtain ⟨m₀, int, form, same⟩ := exists_integral (G := G) (e := A.e) V free.1 pole pre
  obtain ⟨B, m, fin, eq, le⟩ := exists_finiteType 𝔊 m₀ (word A.v ++ w).length
  have like (i) (l : i ≤ w.length) : Like G (G.chamber (word A.v ++ w) (m.map (B.val : B →+* Ω)) (A.len + i)) (((A.family W).map α).ch i) := by
    rw [(A.map_family W α).2, G.chamber_congr fun a h => ⟨rfl, eq a (h.trans_le (by simpa))⟩]; exact same (A.len + i) (by simpa)
  let t : Tour B 𝔖 := ⟨word A.v, (A.family W).le, m, over_of_map (fun _ : Unit => (B.val : B →+* Ω)) (by simp) fun _ => Tour.closed_of _ like⟩
  obtain ⟨D, _, left, right⟩ : ∃ D : Subalgebra 𝔊.k Ω, Algebra.FiniteType 𝔊.k D ∧ α.range ≤ D ∧ B ≤ D := ⟨α.range ⊔ B, (Subalgebra.fg_iff_finiteType _).1
    (.sup ((Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ α.rangeRestrict_surjective)) (B.fg_iff_finiteType.2 fin)), le_sup_left, le_sup_right⟩
  refine ⟨B, D, α.codRestrict D fun r => left ⟨r, rfl⟩, Subalgebra.inclusion right, rfl, rfl, fun b => le O int b.2, t,
    fun i l => .of_map (φ := (D.val : D →+* Ω)) (by rw [← Tour.ball_chamber_map, ← Tour.ball_chamber_map]; exact like i l) Subtype.val_injective, fun {a _} special h => h.rank_lt free ?_⟩
  generalize he : Function.update A.e j (!A.e j) = e at form ⊢
  have this (i) (l : i ≤ j) : ∃ c : B, m i = chart e (fun _ => c) i ∧ c.1 = Function.update (A.coord (α ∘ W.c)) j (-(A.coord (α ∘ W.c) j)⁻¹) i := by
    have h := (eq i (l.trans_lt free.1)).trans (form i l)
    generalize Function.update (A.coord (α ∘ W.c)) j _ = c at h
    obtain ⟨x, hx⟩ : ∃ x : B, x.1 = c i := by
      have p := congr($h 0 0); have q := congr($h 1 0)
      simp only [chart, SL2.mul_apply] at p q
      revert p q; cases e i <;> intro p q
      exacts [⟨m i 1 0, by simpa using q⟩, ⟨m i 0 0, by simpa using p⟩]
    refine ⟨x, Matrix.SpecialLinearGroup.ext _ _ fun a b => Subtype.ext ?_, hx⟩
    have : chart e c i = Gal.map (B.val : B →+* Ω) (chart e fun _ => x) i := by rw [map_chart]; simp [chart, hx]
    exact congr($(h.trans this) a b)
  choose! c hm hc using this
  refine fun i l => pos_chart (c := a ∘ c) (l.trans free.1) fun i h => ⟨?_, fun fixed => special _ ?_⟩
  · exact (congrArg _ (hm i (by omega))).trans (congrFun (map_chart e _ (a : B →+* 𝔊.k)) i)
  rw [Subalgebra.val_apply, hc i (by omega)]
  obtain rfl | ne := eq_or_ne i j
  · rw [Function.update_self, Valuation.map_neg]; exact V.inv_mem_nonunits_iff.2 (.inr pole)
  rw [IsFree, path_congr (e' := A.e) fun _ _ => he ▸ Function.update_of_ne (by omega) ..] at fixed
  simp [ne, A.coord_fixed _ fixed]

variable {A} in
theorem Limit.moving (L : A.Limit W α V) (a : L.B →ₐ[𝔊.k] 𝔊.k) : (L.tour.map a).moving ⊆ A.span :=
  (Tour.moving_map a).trans <| (Tour.moving_inj L.right (.of_comp (f := L.D.val) (by rw [← AlgHom.coe_comp, L.right_eq]; exact Subtype.val_injective))).trans <|
    L.equiv.moving ▸ (Tour.moving_map _).trans (A.moving_subset _)

end Cell
end ArthurParameters.Carrier.Extend
