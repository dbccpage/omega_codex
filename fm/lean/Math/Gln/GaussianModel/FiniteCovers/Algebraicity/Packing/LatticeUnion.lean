import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Filter

structure Rising (α : ℕ → Type) [∀ n, Lattice (α n)] [∀ n, BoundedOrder (α n)] [∀ n, RankLattice (α n)] where
  next (n) : Map (α n) (α (n + 1))
  isEmb (n) : (next n).IsEmb

namespace Rising
variable {α : ℕ → Type} [∀ n, Lattice (α n)] [∀ n, BoundedOrder (α n)] [∀ n, RankLattice (α n)] (T : Rising α)

def stable : Sublattice (∀ n, α n) where
  carrier := {x | ∀ᶠ n in atTop, x (n + 1) = T.next n (x n)}
  supClosed' x a y b := (Eventually.and a b).mono fun n h => by simp only [Pi.sup_apply, h, (T.isEmb n).sup]
  infClosed' x a y b := (Eventually.and a b).mono fun n h => by simp only [Pi.inf_apply, h, (T.isEmb n).inf]

def Union := Quotient ((atTop.productSetoid α).comap ((↑) : T.stable → _))

variable {T}

def cls (x : T.stable) : T.Union := Quotient.mk _ x
theorem cls_eq {x y : T.stable} : cls x = cls y ↔ ∀ᶠ n in atTop, x.1 n = y.1 n := Quotient.eq

instance : Lattice T.Union := by
  refine @Lattice.mk' _ ⟨Quotient.map₂ (· ⊔ ·) fun _ _ a _ _ b => (Eventually.and a b).mono fun _ h => congrArg₂ (· ⊔ ·) h.1 h.2⟩
    ⟨Quotient.map₂ (· ⊓ ·) fun _ _ a _ _ b => (Eventually.and a b).mono fun _ h => congrArg₂ (· ⊓ ·) h.1 h.2⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨x⟩ ⟨y⟩
  exacts [congrArg cls (sup_comm x y), Quotient.ind fun z => congrArg cls (sup_assoc x y z), congrArg cls (inf_comm x y),
    Quotient.ind fun z => congrArg cls (inf_assoc x y z), congrArg cls (sup_inf_self (a := x) (b := y)), congrArg cls (inf_sup_self (a := x) (b := y))]

theorem cls_le {x y : T.stable} : cls x ≤ cls y ↔ ∀ᶠ n in atTop, x.1 n ≤ y.1 n :=
  (cls_eq (x := x ⊔ y)).trans (eventually_congr (.of_forall fun _ => sup_eq_right))

instance : BoundedOrder T.Union where
  bot := cls ⟨⊥, Eventually.of_forall fun n => (T.next n).bot.symm⟩
  top := cls ⟨⊤, Eventually.of_forall fun n => (T.next n).top.symm⟩
  bot_le := Quotient.ind fun _ => cls_le.2 (.of_forall fun _ => bot_le)
  le_top := Quotient.ind fun _ => cls_le.2 (.of_forall fun _ => le_top)

theorem exists_rank (X : T.Union) : ∃ r, ∀ x, cls x = X → ∀ᶠ n in atTop, rk (x.1 n) = r := by
  obtain ⟨y⟩ := X
  obtain ⟨m, h⟩ := eventually_atTop.1 y.2
  refine ⟨rk (y.1 m), fun x e => ?_⟩
  filter_upwards [cls_eq.1 e, eventually_ge_atTop m] with n e l
  rw [e]; clear e
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih => rw [h n l, (T.isEmb n).rk_eq, ih]

def rank (X : T.Union) : ℝ := (exists_rank X).choose
theorem rank_eq (x : T.stable) : ∀ᶠ n in atTop, rk (x.1 n) = rank (cls x) := (exists_rank _).choose_spec x rfl

instance : RankLattice T.Union where
  rk := rank
  rk_bot := let ⟨_, h⟩ := (rank_eq _).exists; h.symm.trans rk_bot
  rk_sup_add_inf := Quotient.ind₂ fun x y => by
    obtain ⟨n, a, b, c, d⟩ := ((rank_eq x).and ((rank_eq y).and ((rank_eq (x ⊔ y)).and (rank_eq (x ⊓ y))))).exists
    exact (congrArg₂ (· + ·) c d).symm.trans ((rk_sup_add_inf (x.1 n) (y.1 n)).trans (congrArg₂ _ a b))
  rk_strictMono := Quotient.ind₂ fun x y (h : cls x < cls y) => by
    obtain ⟨n, k, l, a, b⟩ := ((not_eventually.1 (mt cls_eq.2 h.ne)).and_eventually ((cls_le.1 h.le).and ((rank_eq x).and (rank_eq y)))).exists
    exact a.symm.trans_lt ((rk_strictMono (l.lt_of_ne k)).trans_eq b)

variable (T)

def orbit {m : ℕ} (a : α m) : T.stable := ⟨fun n => if h : m ≤ n then Nat.leRecOn h (T.next _) a else ⊥,
  (eventually_ge_atTop m).mono fun n h => by simp only [h, h.trans n.le_succ, dite_true, Nat.leRecOn_succ h]⟩

theorem orbit_self {m : ℕ} (a : α m) : (T.orbit a).1 m = a := by simp [orbit, Nat.leRecOn_self]
theorem orbit_succ {m n : ℕ} (h : m ≤ n) (a : α m) : (T.orbit a).1 (n + 1) = T.next n ((T.orbit a).1 n) := by
  simp only [orbit, h, h.trans n.le_succ, dite_true, Nat.leRecOn_succ h]

theorem orbit_emb (m : ℕ) : ∀ᶠ n in atTop, ∃ f : Map (α m) (α n), f.IsEmb ∧ ∀ a, (T.orbit a).1 n = f a := by
  filter_upwards [eventually_ge_atTop m] with n l
  induction n, l using Nat.le_induction with
  | base => exact ⟨.id, ⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩, T.orbit_self⟩
  | succ n l ih =>
    obtain ⟨f, h, e⟩ := ih
    have k := T.isEmb n
    exact ⟨(T.next n).comp f, ⟨⟨by simp [k.rk_eq, h.rk_eq]⟩, by simp [h.inf, k.inf]⟩, by simp [T.orbit_succ l, e]⟩

theorem exists_union : ∃ g : ∀ n, Map (α n) (Flag.Compl T.Union), (∀ n, (g n).IsEmb) ∧ ∀ n a, g (n + 1) (T.next n a) = g n a := by
  have inf (m) (a b : α m) : cls (T.orbit (a ⊓ b)) = cls (T.orbit a) ⊓ cls (T.orbit b) :=
    (cls_eq (y := T.orbit a ⊓ T.orbit b)).2 ((T.orbit_emb m).mono fun n ⟨f, h, e⟩ => by rw [e, h.inf, ← e, ← e]; rfl)
  have r (m) (a : α m) : rk (cls (T.orbit a)) = rk a := by
    obtain ⟨n, k, f, h, e⟩ := ((rank_eq (T.orbit a)).and (T.orbit_emb m)).exists
    exact k.symm.trans (by rw [e, h.rk_eq])
  refine ⟨fun m => Compl.emb.comp (.ofRk _ (.of_map_inf (inf m)) (cls_eq.2 ((T.orbit_emb m).mono fun n ⟨f, _, e⟩ => (e _).trans f.top)) (r m)),
    fun m => ⟨⟨by simp [Compl.isEmb.rk_eq, r]⟩, by simp [Compl.isEmb.inf, inf]⟩, fun m a => congrArg Compl.emb (cls_eq.2 ?_)⟩
  filter_upwards [eventually_ge_atTop (m + 1)] with n l
  induction n, l using Nat.le_induction with
  | base => rw [orbit_self, T.orbit_succ le_rfl, orbit_self]
  | succ n l ih => rw [T.orbit_succ l, ih, T.orbit_succ (by omega)]

end Rising
end FiniteCoverTheory.Pack
