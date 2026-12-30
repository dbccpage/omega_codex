import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.LocalDegrees

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index

variable {I : Index} {X : Primes} {A B R : Carrier I} {L : MarkedPrimeParameters I X} {F : Elements I}

def MarkedPrimeParameters.m (L : MarkedPrimeParameters I X) : I.K := 2 * L.P ^ 3

theorem MarkedPrimeParameters.m_pos (L : MarkedPrimeParameters I X) : 0 < L.m := mul_pos two_pos (pow_pos L.P_pos 3)

@[simp] theorem MarkedPrimeParameters.size_m (L : MarkedPrimeParameters I X) (q : I.P) : (q.ofSize L.m).size = L.m := q.size_ofSize L.m_pos.le

structure Poles (L : MarkedPrimeParameters I X) where
  Q : PrimeSet I
  few : Q.IsSparsePrimeSet
  subset : ∀ q ∈ Q, q ∈ PrimeSet.window L.P
  split : ∀ q ∈ Q, q.Has X.Split
  notMem : ∀ q ∈ Q, q ∉ L.primes
  p₁ : I.P
  good : p₁.Has X.Good
  small : p₁.log < L.P
  Λ : I.K
  Λ_pos : 0 < Λ

namespace Poles
variable (D : Poles L) {a a' : I.K} {q q' : I.P}

theorem card_pos : 0 < D.Q.card.val := N.val_pos.2 (D.Q.card_pos D.few)

theorem exists_index : ∃ k : I.P → I.N, Internal k ∧ (∀ q, k q < D.Q.card) ∧ (∀ q ∈ D.Q, ∀ q' ∈ D.Q, k q = k q' → q = q') ∧
    ∃ e : I.N → I.P, Internal e ∧ (∀ j < D.Q.card, e j ∈ D.Q ∧ k (e j) = j) ∧
      ∀ f, Internal f → D.Q.card.val * D.Q.family.mean f = D.Q.card.sum fun j => f (e j) := by
  obtain ⟨e, k, he, hk, mem, l, r, m⟩ := D.Q.exists_list D.few
  have this q (h : q ∈ D.Q) : (if k q < D.Q.card then k q else 0) = k q := ite_eq_left (r q h).1
  refine ⟨fun q => if k q < D.Q.card then k q else 0, by fun_prop, fun q => ?_, fun q h q' h' E => ?_,
    e, he, fun j h => ⟨mem j, (this _ (mem j)).trans (l j h)⟩, m⟩
  · dsimp only; split_ifs with h
    exacts [h, D.Q.card_pos D.few]
  · rw [← (r q h).2, ← (r q' h').2, ← this q h, ← this q' h']; exact congrArg e E

def index : I.P → I.N := D.exists_index.choose

@[fun_prop] theorem internal_index : Internal D.index := D.exists_index.choose_spec.1
theorem index_lt (q) : D.index q < D.Q.card := D.exists_index.choose_spec.2.1 q
theorem index_inj (h : q ∈ D.Q) (h' : q' ∈ D.Q) : D.index q = D.index q' → q = q' := D.exists_index.choose_spec.2.2.1 q h q' h'
theorem index_onto : ∀ j < D.Q.card, ∃ q ∈ D.Q, D.index q = j :=
  let ⟨e, _, h, _⟩ := D.exists_index.choose_spec.2.2.2; fun j lt => ⟨e j, h j lt⟩

open Classical in
theorem mean_ite (h : q ∈ D.Q) (c : I.K) : (D.Q.family.mean fun p => if p = q then c else 0) = c / D.Q.card.val := by
  obtain ⟨e, k, he, -, -, l, r, m⟩ := D.Q.exists_list D.few
  rw [eq_div_iff D.card_pos.ne', mul_comm, m _ (by fun_prop), N.sum_eq_single _ (r q h).1, ite_eq_left (r q h).2]
  exact fun j lt ne => ite_eq_right fun E : e j = q => ne (by rw [← E, l j lt])

abbrev Res := (int I).pow D.Q.card

abbrev Vars := (Conj I X).prod D.Res

def res (q : I.P) : D.Res.Hom (int I) := .eval _ _ (D.index q)
def only (q : I.P) : (int I).Hom D.Res := .single _ _ (D.index q)

@[fun_prop] theorem internal_res : Internal D.res := by unfold res; fun_prop
@[fun_prop] theorem internal_only : Internal D.only := by unfold only; fun_prop

@[simp] theorem res_only (x : F.E (int I)) : D.res q (D.only q x) = x := by simp [res, only, index_lt]

theorem res_only_of_ne (h : q ∈ D.Q) (h' : q' ∈ D.Q) (ne : q ≠ q') (x : F.E (int I)) : D.res q (D.only q' x) = 0 := by
  simp [res, only, mt (D.index_inj h h') ne]

abbrev y (σ : X.G) : D.Vars.Hom (int I) := (Conj.get σ).comp (.fst _ _)
abbrev k (q : I.P) : D.Vars.Hom (int I) := (D.res q).comp (.snd _ _)
abbrev inY (σ : X.G) : (int I).Hom D.Vars := (Conj.put σ).prod 0
abbrev inK (q : I.P) : (int I).Hom D.Vars := .prod 0 (D.only q)

abbrev pole (q : I.P) (γ : X.G) : D.Vars.Hom D.Vars := (D.inY γ - q.ofSize L.m • D.inK q).comp (D.y γ)

abbrev numerator (q : I.P) (γ : X.G) : D.Vars.Hom (int I) := q.ofSize L.m • D.y γ + D.k q

@[simps] def poleMark (ha : 0 < a) (γ : X.G) : Mark D.Vars where
  pole q := D.pole q γ
  form q := (D.inK q).comp (D.numerator q γ)
  modulus q := q.ofSize L.m
  up := D.Λ / a
  down := a * D.Λ
  up_nonneg := (div_pos D.Λ_pos ha).le
  down_nonneg := (mul_pos ha D.Λ_pos).le
  internal_pole := by fun_prop
  internal_form := by fun_prop
  internal_modulus := by fun_prop
  modulus_ne_zero := by simp
  pole_pole := by simp
  form_pole := by simp

@[simps] def legMark (A : Carrier I) (ha : 0 ≤ a) : Mark A :=
  ⟨fun _ => 0, fun _ => .id _, (·.pow 1), 0, a, le_rfl, ha, by fun_prop, by fun_prop, by fun_prop, by simp, by simp, by simp⟩

@[simps] def twistMark (A : Carrier I) (ha : 0 ≤ a) : Mark A :=
  ⟨fun _ => .id _, fun _ => 0, fun _ => 1, (100 * a)⁻¹, 0, by positivity, le_rfl, by fun_prop, by fun_prop, by fun_prop,
    by simp, by simp, by simp⟩

theorem p₁_notMem : D.p₁ ∉ PrimeSet.window L.P := fun h => (PrimeSet.le_log L.large_P h).not_gt D.small

@[simps] def base (ha : 0 ≤ a) (w : A.Widths) : Marking X Bool A where
  primes b := cond b L.primes (.single D.p₁)
  mark b _ := cond b (legMark A ha) (twistMark A ha)
  width := w
  disjoint {b b' p} := by
    have := mt (L.subset _) D.p₁_notMem
    cases b <;> cases b' <;> aesop
  good {b p} := by cases b; exacts [fun h => PrimeSet.mem_single.1 h ▸ D.good, L.good p]
  split _ := .inr fun _ => rfl
  few := .inl fun b => by cases b <;> simp [L.few]

abbrev line (ha : 0 < a) : Marking X Bool (int I) := D.base ha.le 0

def widths : D.Vars.Widths := (Conj.widths X L.w).prod ((Widths.const _ (L.w + L.m)).pow _)

@[simps] def sub (ha : 0 < a) : Marking X (Option Bool) D.Vars where
  primes b := b.elim D.Q (D.base ha.le D.widths).primes
  mark b := b.elim (D.poleMark ha) (D.base ha.le D.widths).mark
  width := D.widths
  disjoint {b b' p} := by
    have this b (h : p ∈ D.Q) : p ∉ (D.base ha.le D.widths).primes b := by
      cases b
      exacts [fun k => D.p₁_notMem (PrimeSet.mem_single.1 k ▸ D.subset _ h), D.notMem p h]
    cases b <;> cases b'
    exacts [fun _ _ => rfl, fun h k => (this _ h k).elim, fun k h => (this _ h k).elim,
      fun h k => congrArg some (Marking.disjoint _ h k)]
  good {b p} := by cases b; exacts [fun h => (D.split p h).mono fun _ => X.good_of_split, Marking.good _]
  split b := by cases b; exacts [.inl D.split, .inr fun _ => rfl]
  few := .inl (by rintro (_ | _ | _) <;> simp [L.few, D.few])

@[simps] def ext (ha : 0 < a) (g : R.Hom D.Res) : Extension X (Option Bool) R D.Vars where
  sub := D.sub ha
  shear b _ := (b.elim (Hom.inr _ _) fun _ => 0).comp g
  internal _ := by fun_prop
  few := by rintro (_ | _ | _) <;> simp [L.few, D.few]

abbrev total (ha : 0 < a) (g : R.Hom D.Res) (w : R.Widths) := (D.ext ha g).total w

def depth (a : I.K) : I.K := (a + a⁻¹) * D.Λ

def step (a : I.K) : I.K := D.depth a / D.Q.card.val

def share (a : I.K) : I.K := (1 + a ^ 2)⁻¹

variable (ha : 0 < a) (g : R.Hom D.Res) (w : R.Widths)

theorem block_sub : (D.sub ha).Block D.Q (D.depth a) (share a) := by
  have := D.Λ_pos
  refine ⟨rfl, by unfold depth; positivity, by unfold share; positivity, inv_lt_one_of_one_lt₀ (by nlinarith), fun _ => ?_,
    fun _ => ?_⟩ <;> simp only [sub_mark, Option.elim, poleMark_up, poleMark_down, share, depth] <;> field

theorem block_total : (D.total ha g w).Block D.Q (D.depth a) (share a) := { D.block_sub ha with }

include ha in
theorem step_pos : 0 < D.step a := div_pos (D.block_sub ha).pos D.card_pos

include ha in
theorem log_step : (D.step a).log = (D.depth a).log - D.Q.logCard := by
  rw [step, K.log_div (D.block_sub ha).pos D.card_pos, D.Q.logCard_eq D.few]

@[simp] theorem mem_pi {M : Model I} {K : M.Noise (int I)} {x} : x ∈ Noise.pi D.Q.card (fun _ => K) ↔ ∀ q ∈ D.Q, D.res q x ∈ K :=
  (Noise.mem_pi (Y := fun _ => K)).trans ⟨fun h q _ => h _ (D.index_lt q), fun h j lt =>
    let ⟨q, k, e⟩ := D.index_onto j lt; e ▸ h q k⟩

theorem box_eq (M : Model I) (t) :
    M.box D.widths t = ((M.β (L.w + t)).conj X).prod (.pi D.Q.card fun _ => M.β (L.w + L.m + t)) := by simp [widths]

theorem only_mem {M : Model I} {K : M.Noise (int I)} {x} (h : x ∈ K) (q q') : D.res q' (D.only q x) ∈ K := by
  simp only [res, only, Hom.eval_single]; split_ifs
  exacts [h, zero_mem _]

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Conj.get_put_mem {M : Model I} {K : M.Noise (int I)} {x} (h : x ∈ K) (σ τ : X.G) : Conj.get τ (Conj.put σ x) ∈ K := by
  rw [Conj.get_put]; split_ifs
  exacts [h, zero_mem _]

theorem map_inY_le_box (M : Model I) (t σ) : (M.β (L.w + t)).map (D.inY σ) ≤ M.box D.widths t :=
  Noise.map_le_iff.2 fun x h => by simp [box_eq, -Conj.get_put, Conj.get_put_mem h]

theorem map_inK_le_box (M : Model I) (t q) : (M.β (L.w + L.m + t)).map (D.inK q) ≤ M.box D.widths t :=
  Noise.map_le_iff.2 fun x h => by simp [box_eq, D.only_mem h]

theorem cong_pole {γ} {x : F.E D.Vars} : (D.poleMark ha γ).Cong q x ↔ ∃ z, D.k q x = q.ofSize L.m • z :=
  ⟨fun ⟨z, e⟩ => ⟨D.k q z - D.y γ x, by simpa [smul_sub, eq_sub_iff_add_eq'] using congrArg (D.k q ·) e⟩,
    fun ⟨z, e⟩ => ⟨D.inK q (D.y γ x + z), by simp_all⟩⟩

theorem cong_leg (ha : 0 ≤ a) {x : F.E A} : (legMark A ha).Cong q x ↔ ∃ z, x = q.pow 1 • z := by simp [Mark.Cong]

theorem maps_base (ha : 0 ≤ a) (w : A.Widths) (w' : B.Widths) (f : A.Hom B) : (D.base ha w).Maps (D.base ha w') f 1 where
  primes := rfl
  pos := one_pos
  layer {b _ _ _ x} _ := by
    cases b <;> refine Mark.layer_of one_pos (by simp) ?_
    · simp
    · exact fun _ h => (cong_leg ha).2 (((cong_leg ha).1 (h (by simp))).elim fun z e => ⟨f z, by simp [e]⟩)

theorem maps_snd : (D.total ha g w).rest.Maps (D.sub ha).rest (.snd _ _) 1 where
  primes := rfl
  pos := one_pos
  layer {b _ _ _ x} _ := by
    obtain ⟨r, x, rfl⟩ := exists_couple x
    exact Mark.layer_of one_pos (by simp +contextual) fun _ h => by simpa [Mark.cong_extend] using h

theorem maps_inr : (D.sub ha).rest.Maps (D.total ha g w).rest (.inr _ _) 1 :=
  ⟨rfl, one_pos, fun {b} => ((D.ext ha g).maps_inr w).layer (b := some b)⟩

theorem maps_fst : (D.total ha g w).rest.Maps (D.base le_rfl w) (.fst _ _) 1 where
  primes := rfl
  pos := one_pos
  layer {b _ _ _ x} _ := by
    obtain ⟨r, x, rfl⟩ := exists_couple x
    exact Mark.layer_of one_pos (fun h => .inr (.inl (by rw [← h]; simp))) (by cases b <;> simp)

theorem maps_inl : (D.base le_rfl w).Maps (D.total ha g w).rest (.inl _ _) 1 where
  primes := rfl
  pos := one_pos
  layer {b _ _ _ x} _ := Mark.layer_of one_pos (by cases b <;> simp) fun _ _ => ⟨0, by simp⟩

abbrev perm (σ : X.G) : D.Vars.Hom D.Vars := .prodMap (Conj.lift fun τ => Conj.get (τ * σ⁻¹)) (.id _)

@[simp] theorem perm_one [F.Separated] (x : F.E (Conj I X)) : Conj.lift Conj.get x = x := by ext; simp

theorem maps_turn (ha' : 0 < a') (σ) {s} (down : s * a' ≤ a) (up : a' ≤ s * a) :
    ((D.total ha g w).turn σ).Maps (D.total ha' g w) (.prodMap (.id _) (D.perm σ)) s := by
  have pos : 0 < s := pos_of_mul_pos_left (ha'.trans_le up) ha.le
  have := D.Λ_pos
  refine ⟨rfl, pos, fun {b γ q _ x} _ => ?_⟩
  obtain ⟨r, x, rfl⟩ := exists_couple x
  rcases b with _ | _ | _ <;> refine Mark.layer_of pos (fun h => ?_) fun k h => ?_
  · refine .inr (.inr ⟨show D.Λ / a ≤ s * (D.Λ / a') by field_simp; linarith, ?_⟩)
    rw [← h]
    classical simp [Conj.ext_iff]
  · simpa [Mark.cong_extend, cong_pole] using h (show s * (a' * D.Λ) ≤ a * D.Λ by nlinarith)
  · refine .inr (.inr ⟨show (100 * a)⁻¹ ≤ s * (100 * a')⁻¹ by field_simp; linarith, ?_⟩)
    simpa using h
  · exact (k rfl).elim
  · exact .inl rfl
  · obtain ⟨z, e⟩ : ∃ z, x = q.pow 1 • z := by simpa [Mark.cong_extend, cong_leg] using h down
    suffices ∃ z, D.perm σ x = q.pow 1 • z by simpa [Mark.cong_extend, cong_leg] using this
    exact ⟨D.perm σ z, by rw [e, Hom.app_smul]⟩

theorem free {p : I.P} {γ} (good : p.Has X.Good) (h : p ∉ L.primes) (k : p ∉ D.Q) (ne : p ≠ D.p₁) (split : γ = none ∨ p.Has X.Split) :
    (D.total ha g w).Free p γ := ⟨good, by rintro (_ | _ | _) <;> simpa, split⟩

end Poles
end FiniteCoverTheory.DivisibilityMarkings
