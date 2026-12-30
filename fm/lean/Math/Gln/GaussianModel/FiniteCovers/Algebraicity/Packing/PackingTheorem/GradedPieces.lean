import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.FlagLocalTerm
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.BranchingPathCost

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Set Filter Real
universe v

namespace Tower
variable {E L ι : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] (T : Tower E L)
  {A B : L} {X Z : Flag L}

def InvolvesFinitelyManyFactors (A : L) : Prop := ∀ᶠ n in atTop, T.old n A

structure Holds (X : Flag L) : Prop where
  bdd : Bdd X
  old : ∀ᶠ n in atTop, X.In (T.old n)

theorem isLat : IsLat T.InvolvesFinitelyManyFactors where
  bot := T.fresh.mono fun _ h => h.lat.bot
  top := T.fresh.mono fun _ h => h.lat.top
  inf a b := by filter_upwards [T.fresh, a, b] with n h using h.lat.inf
  sup a b := by filter_upwards [T.fresh, a, b] with n h using h.lat.sup

theorem eventually_copy_mem_stage (n) : ∀ᶠ k in atTop, ∀ e, T.old k (T.copy n e) := (eventually_ge_atTop _).mono fun _ l e => T.mono l _ (T.mem n e)
theorem holds_copy {F : Flag E} (h : Bdd F) (n) : T.Holds (F.map (T.copy n)) := ⟨h.map _, (T.eventually_copy_mem_stage n).mono fun _ h _ => h _⟩
theorem holds_zero : T.Holds 0 := ⟨bdd_const 0, T.fresh.mono fun _ h => h.lat.zero⟩

variable {T}

theorem Holds.step (h : T.Holds X) (s) : T.InvolvesFinitelyManyFactors (X s) := h.old.mono fun _ h => h s
theorem Holds.shift (h : T.Holds X) (c) : T.Holds (X.shift c) := ⟨h.bdd.shift c, h.old.mono fun _ h => h.shift c⟩

theorem Holds.smul (h : T.Holds X) (c : ℝ) : T.Holds (c • X) :=
  ⟨h.bdd.smul c, by filter_upwards [T.fresh, h.old] with n f h using h.smul f.lat c⟩

theorem Holds.add [CompleteSpace L] (h : T.Holds X) (k : T.Holds Z) : T.Holds (X + Z) :=
  ⟨h.bdd.add k.bdd, by filter_upwards [T.fresh, h.old, k.old] with n f h k using h.add k f.lat f.closed⟩

theorem Holds.sup (h : T.Holds X) (k : T.Holds Z) : T.Holds (X ⊔ Z) := by
  obtain ⟨a, b, x⟩ := h.bdd
  obtain ⟨c, d, z⟩ := k.bdd
  rw [lawSupportedIn_Icc_iff₂] at x z
  exact ⟨⟨a, max b d, lawSupportedIn_Icc_iff₂.2 ⟨le_sup_of_le_left x.1, sup_le (x.2.trans (const_mono (by simp))) (z.2.trans (const_mono (by simp)))⟩⟩,
    by filter_upwards [T.fresh, h.old, k.old] with n f h k using h.sup k f.lat⟩

variable (T) in
def oldBetween (A B : L) (n : ℕ) (C : Between A B) : Prop := ∀ k ≥ n, IsLat (T.old k) → T.old k A → T.old k B → T.old k C.1

theorem oldBetween_eq (a : T.InvolvesFinitelyManyFactors A) (b : T.InvolvesFinitelyManyFactors B) : ∀ᶠ n in atTop, T.oldBetween A B n = fun C => T.old n C.1 := by
  filter_upwards [T.fresh, a, b] with n f a b
  ext C
  exact ⟨fun h => h n le_rfl f.lat a b, fun h _ l _ _ _ => T.mono l _ h⟩

def sub (a : T.InvolvesFinitelyManyFactors A) (b : T.InvolvesFinitelyManyFactors B) (l : A ≤ B) : Tower E (Between A B) where
  old := T.oldBetween A B
  copy n := (induce A B).comp (T.copy n)
  mono _ _ l _ h k m := h k (l.trans m)
  fresh := by filter_upwards [T.fresh, a, b, oldBetween_eq a b] with n f a b e using e ▸ f.induce a b l
  mem n e _ l h a b := h.sup (h.inf (T.mono l _ (T.mem n e)) b) (h.inf a b)

theorem predicate_fst_of_sub {a : T.InvolvesFinitelyManyFactors A} {b : T.InvolvesFinitelyManyFactors B} {l C} (h : (sub a b l).InvolvesFinitelyManyFactors C) : T.InvolvesFinitelyManyFactors C.1 := by
  filter_upwards [h, oldBetween_eq a b] with n h e using (congrFun e C).mp h

theorem Holds.sub (h : T.Holds X) (a : T.InvolvesFinitelyManyFactors A) (b : T.InvolvesFinitelyManyFactors B) (l) : (sub a b l).Holds (X.map (induce A B)) :=
  ⟨h.bdd.map _, h.old.mono fun _ x t _ l h a b => h.sup (h.inf (T.mono l _ (x t)) b) (h.inf a b)⟩

variable [Fintype ι] {u c : ℝ} {F : ι → Flag L}

variable (T) in
def least (u : ℝ) (X : Flag L) (F : ι → Flag L) : ℝ := ⨅ Z : {Z // T.Holds Z}, price u X F .univ Z

theorem least_le (hu : u ∈ Ioo 0 1) (h : T.Holds Z) : T.least u X F ≤ price u X F .univ Z :=
  ciInf_le (f := fun Z : {Z // T.Holds Z} => price u X F .univ Z) ⟨0, forall_mem_range.2 fun _ => add_nonneg (moment_nonneg hu.1.le ..)
    (Finset.sum_nonneg fun _ _ => moment_nonneg (sub_nonneg.2 hu.2.le) ..)⟩ ⟨Z, h⟩

theorem le_least (h : ∀ Z, T.Holds Z → c ≤ price u X F .univ Z) : c ≤ T.least u X F :=
  have : Nonempty {Z // T.Holds Z} := ⟨_, T.holds_zero⟩
  le_ciInf fun Z => h _ Z.2

variable (T) in
structure Ladder (C : ℕ → L) (k : ℕ) : Prop where
  old (i) : T.InvolvesFinitelyManyFactors (C i)
  le (i) : C (i + 1) ≤ C i
  top : C 0 = ⊤
  bot : C k = ⊥

theorem Ladder.sum_least {C k} (h : T.Ladder C k) (hu : u ∈ Ioo 0 1) (x : Bdd X) (f : ∀ x, Bdd (F x)) :
    ∑ i ∈ .range k, (sub (h.old _) (h.old i) (h.le i)).least u (X.map (induce _ _)) (fun x => (F x).map (induce _ _)) ≤ T.least u X F := by
  refine le_least fun Z z => (Finset.sum_le_sum fun i _ => least_le hu (z.sub ..)).trans <|
    (Integrates.sum _ fun i => price_integrates_layer hu (x.map (induce (C (i + 1)) (C i))) (fun x => (f x).map _) (z.bdd.map _) _).le
      (price_integrates_layer hu x f z.bdd _) fun s => ?_
  let g (i) := exp (s / u) * val (-u⁻¹) X (Z s ⊓ C i) +
    exp (-s / (1 - u)) * (∑ x, val (1 - u)⁻¹ (F x) (C i) - ∑ x, val (1 - u)⁻¹ (F x) (Z s ⊓ C i))
  refine le_of_le_of_eq (Finset.sum_le_sum fun i _ => ?_) ((Finset.sum_range_sub' g k).trans (by simp [g, layer, h.top, h.bot]))
  have a := x.val_root hu.1 (Z s ⊓ C i) (C (i + 1))
  have b := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (f x).val_end (sub_pos.2 hu.2) (Z s ⊓ C i) (C (i + 1))
  simp only [inf_assoc, inf_eq_right.2 (h.le i), Finset.sum_add_distrib] at a b
  simp only [g, layer, x.val_induce (h.le i), (f _).val_induce (h.le i), Flag.map_apply, val_induce, inf_eq_left.2 (h.le i), Between.val_top,
    Finset.sum_sub_distrib]
  linear_combination exp (s / u) * a + exp (-s / (1 - u)) * b

end Tower

variable {E : Type v} [Lattice E] [BoundedOrder E] [RankLattice E] {ι : Type}

variable (E ι) in
structure Piece where
  L : Type v
  [lattice : Lattice L]
  [bounded : BoundedOrder L]
  [ranked : RankLattice L]
  [complete : CompleteSpace L]
  T : Tower E L
  X : Flag L
  F : ι → Flag L
  x : T.Holds X
  f (x) : T.Holds (F x)

attribute [instance] Piece.lattice Piece.bounded Piece.ranked Piece.complete

namespace Piece
variable (P : Piece E ι) (u : ℝ)

def ν₀ : P.L → ℝ := val (-u⁻¹) P.X
def ν (x : ι) : P.L → ℝ := val (1 - u)⁻¹ (P.F x)

abbrev part {C k} (h : P.T.Ladder C k) (i : ℕ) (s : ℝ) : Piece E ι where
  L := Between (C (i + 1)) (C i)
  T := P.T.sub (h.old _) (h.old i) (h.le i)
  X := (P.X.map (induce _ _)).shift (-s)
  F x := ((P.F x).map (induce _ _)).shift (-s)
  x := (P.x.sub ..).shift _
  f x := ((P.f x).sub ..).shift _

theorem ν₀_part {C k} (h : P.T.Ladder C k) (i s A) : (P.part h i s).ν₀ u A = exp (s / u) * (P.ν₀ u A.1 - P.ν₀ u (C (i + 1))) := by
  simp only [ν₀, val_shift, P.x.bdd.val_induce (h.le i)]; ring_nf

theorem ν_part {C k} (h : P.T.Ladder C k) (i s x A) : (P.part h i s).ν u x A = exp (-s / (1 - u)) * (P.ν u x A.1 - P.ν u x (C (i + 1))) := by
  simp only [ν, val_shift, (P.f x).bdd.val_induce (h.le i)]; ring_nf

variable [Fintype ι]

structure Stable (σ : ℝ) : Prop where
  le {A} : P.T.InvolvesFinitelyManyFactors A → ∑ x, P.ν u x A ≤ P.ν₀ u A + σ
  full : P.ν₀ u ⊤ - σ ≤ ∑ x, P.ν u x ⊤

def least : ℝ := P.T.least u P.X P.F

def marked (n : ℕ) (R : Flag E) (F : ι → Flag E) : ℝ := P.T.least u (P.X + R.map (P.T.copy n)) fun x => P.F x + (F x).map (P.T.copy n)

theorem marked_zero (n) : P.marked u n 0 (fun _ => 0) = P.least u := by simp [marked, least]

structure Ready (n : ℕ) : Prop where
  fresh : Fresh (P.T.old n) (P.T.copy n)
  x : P.X.In (P.T.old n)
  f (x) : (P.F x).In (P.T.old n)

theorem ready : ∀ᶠ n in atTop, P.Ready n := by
  filter_upwards [P.T.fresh, P.x.old, eventually_all.2 fun x => (P.f x).old] with n using .mk

theorem sum_marked {C k} (h : P.T.Ladder C k) (s : ℕ → ℝ) : ∀ᶠ n in atTop, ∀ u ∈ Ioo 0 1, ∀ R F, Bdd R → (∀ x, Bdd (F x)) →
    ∑ i : Fin k, (P.part h i (s i)).marked u n R F ≤ P.marked u n R F := by
  filter_upwards [P.ready, (eventually_all_finite (finite_Iic k)).2 fun i _ => h.old i] with n r old u hu R F x f
  refine le_trans ?_ (h.sum_least hu (P.x.bdd.add (x.map _)) fun x => (P.f x).bdd.add ((f x).map _))
  rw [Finset.sum_range]
  refine Finset.sum_le_sum fun i _ => Tower.le_least fun Z z => (Tower.least_le hu (z.shift (-s i))).trans_eq ?_
  simp only [shift_add, price_layerIntegral_shift, r.fresh.map_add r.x (old (i + 1) i.2) (old i i.2.le) (h.le i),
    r.fresh.map_add (r.f _) (old (i + 1) i.2) (old i i.2.le) (h.le i)]
  rfl

theorem Stable.sum_sub_le_exp_mul_least_of_stable {P : Piece E ι} {u u' σ ℓ : ℝ} (h : P.Stable u σ) (hu : u ∈ Ioo 0 1) (hu' : u' ∈ Ioo u 1) {K : Finset ι}
    (few : K.card ≤ exp ℓ) : ∑ x ∈ K, P.ν u x ⊤ - σ ≤ exp ((u' - u) * ℓ) * P.least u' := by
  rw [← div_le_iff₀' (exp_pos _)]
  refine Tower.le_least fun Z z => (div_le_iff₀' (exp_pos _)).2 ?_
  have f (x) := (P.f x).bdd
  have w : P.T.Holds ((flagInterpolation (u / u') P.X Z).shift (u * ((u' - u) * ℓ))) := ((P.x.smul _).add (z.smul _)).shift _
  refine (le_branchingPathValue_for_price hu P.x.bdd f w.bdd fun s => ?_).trans (price_layerIntegral_shift_le_exp_mul hu P.x.bdd f z.bdd hu' few)
  have := (Finset.sum_le_univ_sum_of_nonneg (s := K) fun _ => val_nonneg ..).trans (h.le (w.step s))
  simp only [ν, ν₀, Finset.sum_sub_distrib] at this ⊢
  linarith

end Piece
end FiniteCoverTheory.Pack
