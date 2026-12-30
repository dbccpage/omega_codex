import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.TestValues
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.IndependentOperators
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.InnerSymmetries

noncomputable section
namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations Lin.Sub Filter Equiv
open GaussianFoundations.Laurent (Op OpField Lies)
open RamanujanBound.DeFinettiTheory (moved moved_conj moved_inv conj_eq conj_congr exists_finitary stable turnHom turnHom_apply)
variable {R W I : Type} [OpField R] [Ring W] {x : I → Finset (R × W)} {r : I → ℝ} {g π : Perm Site} {S T : Set Site} {p : ℝ}

variable (x r) in
structure Limit where
  M : Lin
  [ranked : Ranked M]
  ρ : R →+* Op M
  w : Site → W →+* Op M
  τ : Perm Site → Op M
  τ_one : τ 1 = 1
  τ_mul {π σ : Perm Site} : (moved π).Finite → (moved σ).Finite → τ π * τ σ = τ (π * σ)
  τ_w {π : Perm Site} (s b) : (moved π).Finite → SemiconjBy (τ π) (w s b) (w (π s) b)
  τ_ρ {π : Perm Site} (a) : (moved π).Finite → Commute (τ π) (ρ a)
  ρ_w (a s b) : Commute (ρ a) (w s b)
  w_w {s t} (a b) : s ≠ t → Commute (w s a) (w t b)
  indep {t : Set (Leaf x)} : t.Finite → t.PairwiseDisjoint Leaf.sites → Indep t (·.op ρ (w ·)) (r ·.index)

attribute [instance] Limit.ranked

namespace Limit
variable (Y : Limit x r)

inductive Gen (S : Set Site) : (Perm Site → Op Y.M) → Prop
  | old {a : R} : Lies S a → Gen S fun g => Y.ρ (g • a)
  | new {s} (b) : s ∈ S → Gen S fun g => Y.w (g s) b
  | perm {π : Perm Site} : (moved π).Finite → moved π ⊆ S → Gen S fun g => Y.τ (g * π * g⁻¹)
  | add {a b} : Gen S a → Gen S b → Gen S fun g => a g + b g
  | mul {a b} : Gen S a → Gen S b → Gen S fun g => a g * b g

def op (u : Leaf x) (g : Perm Site) : Op Y.M := u.op (fun a => Y.ρ (g • a)) fun s => Y.w (g s)

theorem op_one (u) : Y.op u 1 = u.op Y.ρ (Y.w ·) := by simp [op]
theorem op_copy (u : Leaf x) (h g) : Y.op (u.copy h) g = Y.op u (g * h) := by simp [op, Leaf.op, mul_smul]

theorem gen_op (u : Leaf x) : Y.Gen u.sites (Y.op u) := by
  have := Finset.sum_induction (s := x u.index) (fun p (g : Perm Site) => Y.ρ (g • u.perm • p.1) * Y.w (g u.site) p.2) (Y.Gen u.sites) (fun _ _ => .add)
    (by simpa [Pi.zero_def] using Gen.old (Y := Y) (S := u.sites) (a := 0) (.of_fixed smul_zero)) fun p m => .mul (.old (u.lies p m)) (.new p.2 u.mem)
  rwa [Finset.sum_fn] at this

inductive Test : Set Site → (Perm Site → Y.M.Sub Unit) → ℝ → Prop
  | top {S : Set Site} : Test S (fun _ => ⊤) 1
  | range {S : Set Site} (u : Leaf x) : u.sites ⊆ S → Test S (fun g => (Y.op u g).range) (r u.index)
  | ker {S : Set Site} (u : Leaf x) : u.sites ⊆ S → Test S (fun g => (Y.op u g).ker) (1 - r u.index)
  | inf {S T U : Set Site} {P Q} {p q : ℝ} : Test S P p → Test T Q q → Disjoint S T → S ∪ T ⊆ U → Test U (fun g => P g ⊓ Q g) (p * q)
  | sup {S T U : Set Site} {P Q} {p q : ℝ} : Test S P p → Test T Q q → Disjoint S T → S ∪ T ⊆ U → Test U (fun g => P g ⊔ Q g) (1 - (1 - p) * (1 - q))

variable {Y} {a b : Perm Site → Op Y.M} {P : Perm Site → Y.M.Sub Unit}

namespace Gen
variable (h : Y.Gen S a)
include h

theorem mono (l : S ⊆ T) : Y.Gen T a :=
  h.rec (.old <| ·.mono l) (fun b m => .new b (l m)) (fun f m => .perm f (m.trans l)) (fun _ _ => .add) fun _ _ => .mul

theorem copy (k : Perm Site) : Y.Gen (k '' S) fun g => a (g * k) := by
  induction h with
  | old o => simpa [mul_smul] using old (Y := Y) (o.image k)
  | new b m => exact new b ⟨_, m, rfl⟩
  | @perm π f m => simpa [mul_assoc] using perm (Y := Y) (π := k * π * k⁻¹) (moved_conj k π ▸ f.image k) (moved_conj k π ▸ Set.image_mono m)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem fixed (f : ∀ s ∈ S, g s = s) : a g = a 1 := by
  induction h with
  | old o => simp [o.fixed f]
  | perm _ m => simp [conj_eq fun _ n => f _ (m n)]
  | _ => simp [*]

theorem commute (k : Y.Gen T b) (d : Disjoint S T) : Commute (a 1) (b 1) := by
  have pw {S T : Set Site} {π s} (b) (d : Disjoint S T) (f : (moved π).Finite) (m : moved π ⊆ S) (n : s ∈ T) : Commute (Y.τ π) (Y.w s b) := by
    have := Y.τ_w s b f; rwa [not_not.1 fun e => d.ne_of_mem (m e) n rfl] at this
  refine h.rec (fun o => ?_) (fun _ n => ?_) (fun f m => ?_) (fun _ _ => .add_left) (fun _ _ => .mul_left) <;>
    refine k.rec (fun o' => ?_) (fun _ n' => ?_) (fun f' m' => ?_) (fun _ _ => .add_right) (fun _ _ => .mul_right) <;>
    simp only [one_smul, one_mul, inv_one, mul_one, Perm.one_apply]
  exacts [(o.apart o' d).commute.map Y.ρ, Y.ρ_w .., (Y.τ_ρ _ f').symm, (Y.ρ_w ..).symm, Y.w_w _ _ (d.ne_of_mem n n'), (pw _ d.symm f' m' n).symm,
    Y.τ_ρ _ f, pw _ d f m n', by rw [commute_iff_eq, Y.τ_mul f f', Y.τ_mul f' f,
      (Perm.Disjoint.commute fun x => or_iff_not_and_not.2 fun n => Set.disjoint_left.1 d (m n.1) (m' n.2)).eq]]

end Gen

namespace Test
variable (h : Y.Test S P p)
include h

theorem mono (l : S ⊆ T) : Y.Test T P p := by
  obtain _ | ⟨u, m⟩ | ⟨u, m⟩ | ⟨a, b, d, m⟩ | ⟨a, b, d, m⟩ := h
  exacts [.top, .range u (m.trans l), .ker u (m.trans l), a.inf b d (m.trans l), a.sup b d (m.trans l)]

theorem copy (k : Perm Site) : Y.Test (k '' S) (fun g => P (g * k)) p := by
  induction h with
  | top => exact .top
  | range u m => simpa [op_copy] using range (Y := Y) (u.copy k) (Set.image_mono m)
  | ker u m => simpa [op_copy] using ker (Y := Y) (u.copy k) (Set.image_mono m)
  | inf _ _ d m a b => exact a.inf b (Set.disjoint_image_of_injective k.injective d) (Set.image_union .. ▸ Set.image_mono m)
  | sup _ _ d m a b => exact a.sup b (Set.disjoint_image_of_injective k.injective d) (Set.image_union .. ▸ Set.image_mono m)

theorem stable_gen (k : Y.Gen T a) (d : Disjoint T S) : stable (a 1) (P 1) := by
  have c {u : Leaf x} (d : Disjoint T u.sites) (v) : Y.op u 1 (a 1 v) = a 1 (Y.op u 1 v) := congr($((k.commute (Y.gen_op u) d).symm.eq) v)
  induction h with
  | top => exact (stable _).top
  | range u m => exact fun v n => let ⟨z, e⟩ := Op.mem_range.1 n; Op.mem_range.2 ⟨a 1 z, e ▸ c (d.mono_right m) z⟩
  | ker u m => exact fun v n => by simp [c (d.mono_right m), Op.mem_ker.1 n]
  | inf _ _ _ m a b => exact have d := Set.disjoint_union_right.1 (d.mono_right m); (stable _).inf (a d.1) (b d.2)
  | sup _ _ _ m a b => exact have d := Set.disjoint_union_right.1 (d.mono_right m); (stable _).sup (a d.1) (b d.2)

theorem exists_event : ∃ t : Set (Leaf x), t.Finite ∧ t.PairwiseDisjoint Leaf.sites ∧ (∀ u ∈ t, u.sites ⊆ S) ∧
    ∀ y Z, Splits t (Y.op · 1) (r ·.index) y Z → ∃ e, Event (Y.op · 1) y Z t e p ∧ e.range = P 1 := by
  induction h with
  | top => exact ⟨∅, by simp, by simp, by simp, fun _ _ _ => ⟨1, ⟨.one, fun A _ => one_mem A, by simp⟩, by simp⟩⟩
  | range u m => exact ⟨{u}, by simp, by simp, by simpa, fun _ _ h => h.range⟩
  | ker u m => exact ⟨{u}, by simp, by simp, by simpa, fun _ _ h => h.ker⟩
  | inf _ _ d m a b | sup _ _ d m a b =>
    obtain ⟨s, fs, ds, ms, a⟩ := a
    obtain ⟨t, ft, dt, mt, b⟩ := b
    refine ⟨s ∪ t, fs.union ft, ds.union dt fun u a v b _ => d.mono (ms u a) (mt v b), fun u n _ o => m (n.imp (ms u · o) (mt u · o)), fun y Z h => ?_⟩
    obtain ⟨e, a, i⟩ := a y Z (h.mono le_sup_left)
    obtain ⟨f, b, j⟩ := b y Z (h.mono le_sup_right)
    have w : Disjoint s t := Set.disjoint_left.2 fun u a b => d.ne_of_mem (ms u a u.mem) (mt u b u.mem) rfl
    simp only [← i, ← j]
    first | exact h.inf w a b | exact h.sup w a b

theorem rk_eq : rk (P 1) = p := by
  obtain ⟨t, f, d, -, h⟩ := h.exists_event
  obtain ⟨y, Z, s⟩ := Y.indep f d
  obtain ⟨e, a, i⟩ := h y Z (by simpa only [op_one])
  simpa [← i, ← Op.rk_range (x := 1)] using a.norm (fun _ _ => one_mem _) .one

end Test

variable (Y) in
def symmetric : RamanujanBound.DeFinettiTheory.Symmetric Y.M where
  gen S := {a | Y.Gen S a}
  test S := {P | ∃ p, Y.Test S P p}
  gen_mono _ _ l _ h := Gen.mono h l
  test_mono _ _ l _ := .imp fun _ h => h.mono l
  gen_copy k _ h := Gen.copy h k
  test_copy k _ := .imp fun _ h => h.copy k
  gen_fixed f _ h := Gen.fixed h f
  test_fixed := by
    rintro S g f P ⟨p, h⟩
    induction h with
    | top => rfl
    | range u m | ker u m => simp only [((Y.gen_op u).mono m).fixed f]
    | inf _ _ _ m a b | sup _ _ _ m a b => simp only [a fun s n => f s (m (.inl n)), b fun s n => f s (m (.inr n))]
  top _ := ⟨_, .top⟩
  commute d _ h _ k := Gen.commute h k d
  stable d _ k _ := fun ⟨_, h⟩ => h.stable_gen k d
  apart d _ := fun ⟨_, a⟩ _ ⟨_, b⟩ => ⟨⟨_, a.inf b d le_rfl⟩, ⟨_, a.sup b d le_rfl⟩, by rw [a.rk_eq, b.rk_eq]; exact (a.inf b d le_rfl).rk_eq⟩
  inner g U c f := by
    choose θ u o sw using fun t : Finset R => Laurent.exists_swap_of_countable g (Subtype.val : t → R) c f
    choose π fin m ag using exists_finitary g
    have unit (t : Finset R × Finset Site) : IsUnit (Y.ρ (θ t.1) * Y.τ (π t.2)) :=
      have i := moved_inv _ ▸ fin t.2
      ((u _).map Y.ρ).mul (isUnit_iff_exists.2 ⟨Y.τ (π t.2)⁻¹, by simp [Y.τ_mul (fin _) i, Y.τ_mul i (fin _), Y.τ_one]⟩)
    have conj {S a} (h : Y.Gen S a) : ∀ᶠ t : Finset R × Finset Site in atTop ×ˢ atTop, SemiconjBy (Y.ρ (θ t.1) * Y.τ (π t.2)) (a 1) (a g) := by
      induction h with
      | @old a =>
        refine ((eventually_ge_atTop {a}).prod_inl _).mono fun t l => .mul_left ?_ (Y.τ_ρ _ (fin _))
        simpa using SemiconjBy.map (sw t.1 ⟨a, by simpa using l⟩) Y.ρ
      | @new s b =>
        exact ((eventually_ge_atTop {s}).prod_inr _).mono fun t l => .mul_left (Y.ρ_w ..) (by simpa [ag t.2 s (by simpa using l)] using Y.τ_w s b (fin t.2))
      | @perm σ k =>
        have i := moved_conj g _ ▸ k.image g
        refine ((eventually_ge_atTop k.toFinset).prod_inr _).mono fun t l => .mul_left (Y.τ_ρ _ i).symm ?_
        simpa [SemiconjBy, Y.τ_mul (fin _) k, Y.τ_mul i (fin _)] using congrArg Y.τ (conj_congr fun s n => ag _ s (l (k.mem_toFinset.2 n)))
      | add _ _ a b => exact (a.and b).mono fun _ h => h.1.add_right h.2
      | mul _ _ a b => exact (a.and b).mono fun _ h => h.1.mul_right h.2
    refine ⟨.map (fun t h => Y.ρ (h • θ t.1) * Y.τ (h * π t.2 * h⁻¹)) (atTop ×ˢ atTop),
      frequently_map.2 (.of_forall fun t => ⟨by simpa using unit t, ?_⟩), fun S c => ⟨fun a h => ?_, fun P h => ?_⟩⟩
    · obtain ⟨T, l, c, o⟩ := (o t.1).exists_countable
      exact ⟨_, Set.union_subset l fun s n k => m t.2 n (f s k), c.union (fin t.2).countable, .mul (.old (o.mono le_sup_left)) (.perm (fin _) le_sup_right)⟩
    all_goals simp only [eventually_map, one_smul, one_mul, inv_one, mul_one]
    · exact conj h
    obtain ⟨p, h⟩ := h
    clear c
    induction h with
    | top => exact .of_forall fun t => (turnHom (unit t)).map_top
    | range v | ker v =>
      refine (conj (Y.gen_op v)).mono fun t h => (Op.turn_eq_iff (unit t)).2 fun z => ?_
      have b := Op.isUnit_iff_bijective.1 (unit t)
      generalize Y.ρ (θ t.1) * Y.τ (π t.2) = κ at h b
      have e (z) : Y.op v g (κ z) = κ (Y.op v 1 z) := congr($(h.eq) z).symm
      simp only [Op.mem_range, Op.mem_ker]
      first | rw [e, map_eq_zero_iff _ b.1] | rw [b.2.exists]; simp only [e, b.1.eq_iff]
    | inf _ _ _ _ a b | sup _ _ _ _ a b =>
      filter_upwards [a, b] with t a b
      simp only [← a, ← b, ← turnHom_apply (unit t), Hom.map_inf, Hom.map_sup]

end Limit
end GaussianCohomology.DeFinettiTheory
