import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LiftContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders Pair

inductive Sym (G Λ : Type)
  | op (g : G)
  | base (k : ℕ) (x : Λ)
  | low (k : ℕ)
  | up (k : ℕ)

variable {G Λ A B N : Type} {V : Values} [AddCommGroup N] [Module V.R N] {n m k : ℕ} {η : ℝ} {c C : NNReal}

namespace Layout

variable (L : Layout G A B)

@[simps arr] def levels : Layout (Sym G Λ) A B where
  arr m a := .op (L.arr m a)
  tag m | .op g => L.tag m g | .up k => if m < k then 1 else 0 | _ => 1
  tag_arrow := L.tag_arrow

def Within (s : Finset ℕ) (g : G) : Prop := ∀ m ∉ s, L.tag m g = 1

@[simp] theorem within_arr_iff_mem {s a} : L.Within s (L.arr m a) ↔ m ∈ s := by
  have : (0 : FreeRing B) ≠ 1 := fun e => by simpa using congr(FreeRing.lift (R := ℤ) 0 $e)
  simp [Within, L.tag_arrow, this, not_imp_not]

end Layout

variable (Λ V N) in
structure Cube (L : Layout G A B) where
  pair : Finset ℕ →o Pair N V
  ω : G → Module.End V.R N
  β : Λ → Module.End V.R N
  mem {s : Finset ℕ} {g : G} : L.Within s g → ω g ∈ (pair s).ring
  comm (m : ℕ) (g : G) : L.tag m g ≠ 0 → ∀ a, Commute (ω g) (ω (L.arr m a))
  Late (k : ℕ) (x : Λ) : Prop
  late {k : ℕ} {x : Λ} : Late k x → (∀ s ⊆ Finset.range k, β x ∈ (pair s).ring) ∧ ∀ m < k, ∀ a, Commute (β x) (ω (L.arr m a))

namespace Cube

variable {L : Layout G A B} (X : Cube Λ N V L) {R : Rule A B}

open Classical

def op (s : Finset ℕ) : Sym G Λ → Module.End V.R N | .op g => if L.Within s g then X.ω g else 0 | _ => 0

abbrev word (s : Finset ℕ) : Ops (Sym G Λ) V := (X.pair s).ops (X.op s)

def value (m k : ℕ) : Sym G Λ → Module.End V.R N
  | .base j x => if j = k ∧ X.Late k x then X.β x else 0
  | .low j => if j = k then 1 else 0
  | g => X.op (.Ico m k) g

def level (m k : ℕ) : Pair N V := if m ≤ k then X.pair (.Ico m k) else ⊥

theorem level_mono {m' k'} (a : m' ≤ m) (b : k ≤ k') : X.level m k ≤ X.level m' k' := by
  unfold level; split_ifs
  exacts [X.pair.mono (Finset.Ico_subset_Ico a b), by omega, bot_le, bot_le]

theorem le_level {s} (l : m ≤ k) (h : s ⊆ .Ico m k) : X.pair s ≤ X.level m k := by simpa [level, l] using X.pair.mono h

theorem op_mem (s g) : X.op s g ∈ (X.pair s).ring := by cases g <;> simp +contextual [op, ite_mem, X.mem]

theorem value_mem (m k g) : X.value m k g ∈ (X.level m k).ring := by
  unfold level; split_ifs
  · obtain _ | ⟨j, x⟩ | j | _ := g
    exacts [X.op_mem .., ite_mem.2 ⟨fun h => (X.late h.2).1 _ (by simp +contextual [Finset.subset_iff]), by simp⟩, by simp [value, ite_mem], X.op_mem ..]
  · exact mem_bot

abbrev floor (m k : ℕ) : Ops (Sym G Λ) V := (X.level m k).ops (X.value m k)

variable (n) in
def rise (m k : ℕ) : Module.End V.R (∀ k : Fin (n + 1), (X.floor m k).M) :=
  .single _ (fun k : Fin (n + 1) => (X.floor m k).M) (.last n) ∘ₗ incl (X.level_mono le_rfl (Fin.clamp k n).is_le) ∘ₗ .proj (φ := fun k : Fin (n + 1) => (X.floor m k).M) (.clamp k n)

variable (n) in
abbrev sum (m : ℕ) : Ops (Sym G Λ) V :=
  ⟨(Ops.pi fun k : Fin (n + 1) => X.floor m k).space, fun | .up k => X.rise n m k | g => (Ops.pi fun k : Fin (n + 1) => X.floor m k).op g⟩

theorem sum_op {g} (h : ∀ k, g ≠ .up k) (x i) : (X.sum n m).op g x i = (X.floor m i).op g (x i) := by
  cases g
  exacts [rfl, rfl, rfl, (h _ rfl).elim]

theorem commute_sum {g h} (no : ∀ k, g ≠ .up k) (comm : ∀ k, Commute (X.value m k g) (X.value m k (.op h))) : Commute ((X.sum n m).op g) ((X.sum n m).op (.op h)) :=
  LinearMap.ext fun x => funext fun i => by
    simp only [Module.End.mul_apply, X.sum_op no, X.sum_op (g := .op h) nofun]
    exact LinearMap.congr_fun (Pair.commute (comm i)) _

theorem commute_op {g h} (comm : Commute (X.ω g) (X.ω h)) : Commute ((X.sum n m).op (.op g)) ((X.sum n m).op (.op h)) :=
  X.commute_sum nofun fun k => by simp only [value, op]; split_ifs <;> simp [comm]

theorem commute_low (k g) : Commute ((X.sum n m).op (.low k)) ((X.sum n m).op (.op g)) := X.commute_sum nofun fun k => by rw [value]; split_ifs <;> simp

theorem rise_comm {m'} (f : ∀ k : Fin (n + 1), (X.floor m k).M →ₗ[V.R] (X.floor m' k).M)
    (h : ∀ x, f (.last n) (incl (X.level_mono le_rfl (Fin.clamp k n).is_le) x) = incl (X.level_mono le_rfl (Fin.clamp k n).is_le) (f (.clamp k n) x)) (x) :
    LinearMap.piMap f (X.rise n m k x) = X.rise n m' k (LinearMap.piMap f x) :=
  funext fun i => (Pi.apply_single (f ·) (f · |>.map_zero) _ _ i).trans (congrArg (Pi.single (M := fun k : Fin (n + 1) => (X.floor m' k).M) (.last n) · i) (h _))

theorem commute_up {g} (h : ∀ j, k ≤ j → L.tag j g = 1) : Commute ((X.sum n m).op (.up k)) ((X.sum n m).op (.op g)) := .symm <| LinearMap.ext <|
  X.rise_comm (fun i => (X.floor m i).op (.op g)) fun x => by
    have e : X.value m n (.op g) = X.value m (Fin.clamp k n) (.op g) := if_congr (forall_congr' fun j => by have := h j; simp; grind) rfl rfl
    exact (congrArg ((X.level m n).act · _) e).trans (incl_act _ (X.value_mem ..) (e ▸ X.value_mem ..) x).symm

theorem valid_sum : L.levels.Valid (X.sum n m) := by
  rintro j (g | ⟨k, x⟩ | k | k) ne a
  · exact X.commute_op (X.comm j g ne a)
  · refine X.commute_sum nofun fun i => ?_
    simp only [value, op, Layout.within_arr_iff_mem]
    split_ifs with p q
    exacts [(X.late p.2).2 j (Finset.mem_Ico.1 q).2 a, .zero_right _, .zero_left _, .zero_left _]
  · exact X.commute_low ..
  · have : j < k := by_contra fun h => ne (ite_eq_right h)
    exact X.commute_up fun i l => (L.tag_arrow ..).trans (ite_eq_right (by omega))

theorem valid_word (s) : L.levels.Valid (X.word s) := fun j g ne a => Pair.commute <| by
  cases g <;> simp only [op, Layout.levels_arr, Commute.zero_left]
  split_ifs <;> simp [X.comm j _ ne a]

def own (m : ℕ) : Set (Module.End V.R N) :=
  {f | (∀ s, m ∉ s → f ∈ (X.pair s).ring) ∧ (∀ g, L.tag m g = 1 → Commute f (X.ω g)) ∧ ∀ k > m, ∀ x, X.Late k x → Commute f (X.β x)}

abbrev pencil (m : ℕ) : Ops A V := (X.pair {m}).ops fun a => X.ω (L.arr m a)

variable (R c C η n) in
structure Fits : Prop where
  bound : R.C ≤ C
  zero ⦃V : Values⦄ (Y : Ops A V) : (∀ a x, Y.op a x = 0) → R.len Y = 0
  near {s t : Finset ℕ} (h : s ⊆ t) : t ⊆ .range n → (X.pair s).space.dim (incl (X.pair.mono h)).ker ≤ η ∧ codim (incl (X.pair.mono h)) ≤ η
  hall : ∀ m < n, R.Hall η c ((X.pair ∅).ops (Subtype.val : X.own m → _)) (X.pencil m) (incl (X.pair.mono (Finset.empty_subset _)))
  firm : ∀ s ⊆ Finset.range n, ∀ m ∈ s, letI Y := (X.pair s).ops fun a => X.ω (L.arr m a); R.LiftContinuousAt C η Y.type ∧ c * (X.pair ∅).space.len ≤ R.len Y + η

def summand {s} (i : Fin (n + 1)) (h : k = i) (l : m ≤ k) (e : s = Finset.Ico m k) : Summand (X.pair s).space (X.sum n m).space ((X.sum n m).op (.low k)) :=
  have eq : X.level m i = X.pair s := by simp [level, l, e, ← h]
  { i := .single _ (fun k : Fin (n + 1) => (X.floor m k).M) i ∘ₗ incl eq.ge
    p := incl eq.le ∘ₗ .proj (φ := fun k : Fin (n + 1) => (X.floor m k).M) i
    one x := (congrArg (incl eq.le) (Pi.single_eq_same (M := fun k : Fin (n + 1) => (X.floor m k).M) i _)).trans ((incl_incl ..).trans (incl_self ..))
    eq x := funext fun j => by
      rw [X.sum_op (g := .low k) nofun]
      change Pi.single (M := fun k : Fin (n + 1) => (X.floor m k).M) i (incl eq.ge (incl eq.le (x i))) j = _
      obtain rfl | ne := eq_or_ne j i
      exacts [by simp [value, h], by simp [value, ne, h, (Fin.val_ne_of_ne ne).symm]] }

theorem summand_act {s} (i : Fin (n + 1)) (h : k = i) (l : m ≤ k) (e : s = Finset.Ico m k) {g} (no : ∀ k, g ≠ .up k) {f} (eq : X.value m k g = f) (x) :
    (X.summand i h l e).i ((X.pair s).act f x) = (X.sum n m).op g ((X.summand i h l e).i x) := by
  subst h eq
  have same : X.level m i = X.pair s := by simp [level, l, e]
  refine funext fun j => .trans ?_ (X.sum_op no _ j).symm
  change Pi.single (M := fun k : Fin (n + 1) => (X.floor m k).M) i (incl same.ge _) j = (X.floor m j).op g (Pi.single (M := fun k : Fin (n + 1) => (X.floor m k).M) i (incl same.ge x) j)
  rw [incl_act same.ge (same ▸ X.value_mem m i g) (X.value_mem m i g)]
  obtain rfl | ne := eq_or_ne j i <;> simp [*]

def top {s} (l : m ≤ n) (e : s = Finset.Ico m n) {T} (sub : T ⊆ .range .op) {ω} (eq : ∀ g, ω g = T.indicator (X.op s) g) :
    Level T ((X.pair s).ops ω) (X.sum n m) (.low n) where
  __ := X.summand (.last n) rfl l e
  hom g _ x := by
    by_cases i : g ∈ T
    · simp only [eq, Set.indicator_of_mem i]
      obtain ⟨g, rfl⟩ := sub i
      exact X.summand_act (.last n) rfl l e (g := .op g) nofun (by rw [e]; rfl) x
    · simp [eq, i]
  comm g i := let ⟨_, e⟩ := sub i; e ▸ X.commute_low ..

def whole {s} (l : m ≤ n) (e : s = Finset.Ico m n) : Level (.range .op) (X.word s) (X.sum n m) (.low n) := X.top l e le_rfl fun g => by cases g <;> simp [op]

namespace Fits

variable {X} (h : X.Fits n η c C R)
include h

theorem nonneg : 0 ≤ η := (codim_nonneg _).trans (h.near (s := ∅) le_rfl (by simp)).2

theorem near_level {s} (l : m ≤ k) (le : k ≤ n) (sub : s ⊆ .Ico m k) : (X.pair s).space.dim (incl (X.le_level l sub)).ker ≤ η ∧ codim (incl (X.le_level l sub)) ≤ η := by
  generalize X.le_level l sub = p
  revert p
  rw [level, ite_eq_left l]
  exact fun _ => h.near sub fun i => by simp; omega

set_option maxHeartbeats 600000 in
theorem peels : R.Peels L.levels c (2 * C : NNReal) ((n + 1) * (1 + C + c) * η) n L.levels.plain (X.sum n) := by
  have z := h.nonneg
  let arr (m k : ℕ) := (X.floor m k).comap (L.levels.arr m)
  have one {m k} (l : m < k) : ({m} : Finset ℕ) ⊆ .Ico m k := by simpa
  have first {m k} (l : m < k) : (X.pencil m).IsHom (arr m k) .univ (incl (X.le_level l.le (one l))) := fun a _ x => by
    have e : X.value m k (L.levels.arr m a) = X.ω (L.arr m a) := by simp [value, op, l]
    exact (incl_act _ (X.mem (by simp)) (e ▸ X.value_mem ..) x).trans (congrArg ((X.level m k).act · _) e.symm)
  refine ⟨by positivity, fun _ => X.valid_sum, Layout.plain_anti, ?_, fun m lt j le _ Y δ N _ pos all onto len => ?_, fun m lt p => ?_⟩
  · rintro m - _ ⟨j, i, a, rfl⟩ k l
    exact (L.tag_arrow ..).trans (ite_eq_right (by simp at i l; omega))
  · have eq {j k} (a : j ≤ m) (b : m < k) : (X.floor j k).comap (L.levels.arr m) = (X.pair (.Ico j k)).ops fun a => X.ω (L.arr m a) :=
      congrArg₂ Pair.ops (ite_eq_left (by omega) : X.level j k = _) (funext fun _ => by simp [value, op, a, b])
    have sub (j : ℕ) (k : Fin (n + 1)) : Finset.Ico j k ⊆ .range n := fun i => by simp; omega
    have firm := (Rule.liftContinuousAt_pi (Z := fun k : Fin (n + 1) => (X.floor j k).comap (L.levels.arr m)) h.bound h.zero z fun k => (lt_or_ge m k).imp
      (fun l => eq le l ▸ (h.firm _ (sub j k) m (by simp [le, l])).1) fun l a => by simp [value, op, l.not_gt]).weaken (C' := 2 * (2 * C : NNReal))
      (δ := (n + 1) * (1 + C + c) * η) (by positivity) (by positivity) (by push_cast; linarith [C.coe_nonneg])
      (by rw [Fintype.card_fin, Nat.cast_succ]; linarith [show 0 ≤ (n + 1) * (C + c) * η by positivity])
    have mem (a) : L.levels.arr m a ∈ (L.levels (Λ := Λ)).arrows [m] := ⟨m, by simp, a, rfl⟩
    obtain ⟨_, Z, scale⟩ := (X.sum n j).exists_scale pos.le
    replace all := (scale.type ▸ all).comap _ mem
    rw [Ops.type_comap_smul scale.type] at all
    have := firm (X := (X.sum n m).comap (L.levels.arr m)) pos all ⟨onto.comap _ mem, by simpa using len⟩
    have size : c * (X.sum n (m + 1)).space.len ≤ ∑ k : Fin (n + 1), (R.len (arr m k) + (1 + C + c) * η) := by
      rw [show (X.sum n (m + 1)).space.len = _ from Ops.len_pi fun k : Fin (n + 1) => X.floor (m + 1) k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases l : m < k
      · have : (X.floor (m + 1) k).space.len ≤ (X.pair ∅).space.len + η := by
          linarith [(h.near_level l k.is_le (Finset.empty_subset _)).2, codim_eq (incl (X.le_level l (Finset.empty_subset _))),
            (X.pair ∅).space.dim_nonneg (incl (X.le_level l (Finset.empty_subset _))).ker]
        linarith [eq le_rfl l ▸ (h.firm _ (sub m k) m (by simp [l])).2, mul_le_mul_of_nonneg_left this c.coe_nonneg, mul_nonneg C.coe_nonneg z]
      · rw [show (X.floor (m + 1) k).space.len = 0 from (congrArg (·.space.len) (ite_eq_right l : X.level (m + 1) k = ⊥)).trans len_bot, mul_zero]
        exact add_nonneg R.len_mem.1 (by positivity)
    rw [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul, Nat.cast_succ] at size
    rw [R.type_single]
    linarith [show _ ≤ R.len ((X.sum n m).comap (L.levels.arr m)) from R.len_pi fun k : Fin (n + 1) => arr m k]
  let own (k : ℕ) := (X.level (m + 1) k).ops (Subtype.val : X.own m → _)
  have keeps (f : X.own m) (k) : f.1 ∈ (X.level (m + 1) k).ring := by unfold level; split_ifs; exacts [f.2.1 _ (by simp), mem_bot]
  let step (k : ℕ) := incl (X.level_mono m.le_succ (le_refl k))
  have each (k : Fin (n + 1)) : R.Hall ((1 + C + c) * η) c (own k) (arr m k) (step k) := fun U u W w le => by
    by_cases l : m < k
    · refine (R.hall_of_cover (fun _ : Unit => h.hall m lt) c.2 (Q := own k) (g := fun _ => incl (X.le_level l (Finset.empty_subset _)))
        (fun _ f _ => incl_act _ (f.2.1 _ (by simp)) (keeps f k)) (fun _ => first l) (fun _ _ => (incl_incl ..).trans (incl_incl ..).symm) u w le).trans (add_le_add_right ?_ _)
      rw [iSup_const, Fintype.card_unit, Nat.cast_one, ← codim]
      linarith [mul_le_mul (NNReal.coe_mono h.bound) (h.near_level l.le k.is_le (one l)).2 (codim_nonneg _) C.2, mul_nonneg c.coe_nonneg z]
    · rw [h.zero w.quot fun a => W.mkQ_surjective.forall.2 (by simp [arr, value, op, l])]
      have := sub_nonneg.2 ((own k).space.dim_le U)
      positivity
  let ι : (X.sum n (m + 1)).M →ₗ[V.R] (X.sum n m).M := .piMap fun k => step k
  have tag {g} (i : g ∈ (L.levels (Λ := Λ)).plain (m + 1)) := i m (by simp)
  have late {k} (i : .up k ∈ (L.levels (Λ := Λ)).plain (m + 1)) : m < k :=
    by_contra fun no => by simpa using congr(FreeRing.lift (R := ℤ) 0 $((ite_eq_right no).symm.trans (tag i)))
  have zero {k} (l : ¬m < k) : ∀ x : (X.level (m + 1) k).space.M, x = 0 := by
    rw [show X.level (m + 1) k = ⊥ from ite_eq_right l]; exact (cls_surjective _).forall.2 fun v => (cls_eq_zero _).2 v.2
  have hom : (X.sum n (m + 1)).IsHom (X.sum n m) (L.levels.plain (m + 1)) ι := fun g i x => by
    by_cases! no : ∃ k, g = .up k
    · obtain ⟨k, rfl⟩ := no; exact X.rise_comm (k := k) (fun k => step k) (fun _ => (incl_incl ..).trans (incl_incl ..).symm) x
    ext k
    have e : X.value m k g = X.value (m + 1) k g := by
      cases g
      exacts [if_congr (forall_congr' fun j => by have : L.tag m _ = 1 := tag i; simp; grind) rfl rfl, rfl, rfl, rfl]
    exact (congrArg (step k) (X.sum_op no x k)).trans <| (incl_act _ (X.value_mem ..) (e ▸ X.value_mem ..) _).trans <|
      .symm ((X.sum_op no _ k).trans (congrArg ((X.level m k).act · _) e))
  have comm (f : X.own m) : (X.sum n (m + 1)).IsHom (X.sum n (m + 1)) (L.levels.plain (m + 1)) (.piMap fun k => (own k).op f) := fun g i x => by
    by_cases! no : ∃ k, g = .up k
    · obtain ⟨k, rfl⟩ := no; exact X.rise_comm (k := k) (fun k => (own k).op f) (fun _ => (incl_act _ (keeps ..) (keeps ..) _).symm) x
    ext k
    by_cases l : m < k; swap
    · exact (zero l _).trans (zero l _).symm
    rw [X.sum_op no]
    refine (congrArg ((own k).op f) (X.sum_op no x k)).trans (LinearMap.congr_fun (Pair.commute ?_) (x k))
    obtain g | ⟨j, x⟩ | j | j := g <;> simp only [value, op, Commute.zero_right] <;> split_ifs with p
    exacts [f.2.2.1 g (tag i), .zero_right _, f.2.2.2 k l x p.2, .zero_right _, .one_right _, .zero_right _]
  obtain ⟨w, le⟩ := R.cotype_le (S := L.levels.plain (m + 1)) (T := L.levels.arrows [m]) (X := X.sum n m) ⟨X.valid_sum, le_rfl, fun g i => by simpa using tag i,
    fun g i => Ops.isHom_iff.1 (X.valid_sum.isHom fun j k e => by
      obtain rfl := List.mem_singleton.1 k
      simpa using congr(FreeRing.lift (R := ℤ) 0 $(e.symm.trans (tag i))))⟩ p
  have mask (a) : ((X.sum n m).mask (L.levels.arrows [m])).op (L.levels.arr m a) = (X.sum n m).op (L.levels.arr m a) := Set.indicator_of_mem (by exact ⟨m, by simp, a, rfl⟩) _
  have w' : ((X.sum n m).comap (L.levels.arr m)).Stable _ := fun a => by have := w (L.levels.arr m a); rwa [mask] at this
  have := R.hall_of_cover each c.2 (Q := .pi fun k : Fin (n + 1) => own k) (Y := (X.sum n m).comap (L.levels.arr m)) (k := ι)
    (g := .single V.R fun k : Fin (n + 1) => (own k).M) (f := .single V.R fun k : Fin (n + 1) => (arr m k).M) (Ops.isHom_single _) (Ops.isHom_single fun k : Fin (n + 1) => arr m k)
    (fun k x => funext (Pi.apply_single (fun k : Fin (n + 1) => step k) (fun _ => map_zero _) k x))
    (fun f x i => (comm f).mask.solved_le p ⟨x, i, rfl⟩) w' fun x i => hom.mask.solved_le p ⟨x, i, rfl⟩
  rw [R.type_single _ _ w.quot] at le
  have less : R.len (w.quot.comap (L.levels.arr m)) ≤ R.len w'.quot := R.len_le_of_onto (X := w'.quot) (Y := w.quot.comap (L.levels.arr m)) (f := .id)
    (fun a _ => (Submodule.mkQ_surjective _).forall.2 fun x => congrArg Submodule.Quotient.mk (LinearMap.congr_fun (mask a) x).symm) fun x => ⟨x, rfl⟩
  refine (le.trans less).trans (this.trans_eq ?_)
  rw [LinearMap.iSup_range_single, Mod.dim_top, Pi.smul_apply, Pi.smul_apply, ← Ops.type_mask, Ops.type_one, Ops.type]
  simp only [Fintype.card_fin, Nat.cast_succ, smul_eq_mul]; ring

def tower : R.Tower ((n + 1) * (1 + C + c) * η) L.levels c (2 * C) n (.range .op) (X.word (.range n)) :=
  ⟨X.sum n, .low n, h.bound.trans (by simp [two_mul]), h.peels, X.whole n.zero_le (Finset.range_eq_Ico n), fun _ _ ⟨_, _, _, e⟩ => ⟨_, e⟩, fun _ => rfl⟩

end Fits

end Cube

end FormsAsCovers.Summit.Far.Words
