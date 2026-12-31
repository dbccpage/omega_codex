import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameNaturals

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index
open scoped BigOperators

variable {I : Index} {X Y : Type*} [Plots I X] [Plots I Y]

theorem Plots.IsPlot.pair {J J'} {p : I.Seq J → X} {q : I.Seq J' → Y} (h : IsPlot p) (k : IsPlot q) :
    IsPlot fun j : I.Seq fun i => J i × J' i => (p fun i => (j i).1, q fun i => (j i).2) :=
  ⟨Plots.comp (p := p) (fun _ => Prod.fst) (fun _ => .of_forall fun _ => rfl) h,
    Plots.comp (p := q) (fun _ => Prod.snd) (fun _ => .of_forall fun _ => rfl) k⟩

namespace Family
variable (s : Family X) {f g : X → I.K} {a b ε ε' : I.K} {P Q : X → Prop}

theorem exists_mem : ∃ x, x ∈ s := ⟨_, fun _ => Classical.ofNonempty, rfl⟩

def labels : Family (I.Seq s.J) := ⟨s.J, fun j => j, internal_id.isPlot⟩

def map (k : X → Y) (hk : Internal k := by fun_prop) : Family Y := ⟨s.J, fun j => k (s.val j), hk.plot s.plot⟩

theorem plot_prod (t : Family Y) :
    IsPlot fun j : I.Seq fun i => s.J i × t.J i => (s.val fun i => (j i).1, t.val fun i => (j i).2) := s.plot.pair t.plot

def prod (t : Family Y) : Family (X × Y) := ⟨_, _, s.plot_prod t⟩

@[simp] theorem mem_map {k : X → Y} {hk y} : y ∈ s.map k hk ↔ ∃ x ∈ s, k x = y :=
  ⟨fun ⟨j, e⟩ => ⟨_, ⟨j, rfl⟩, e⟩, fun ⟨_, ⟨j, a⟩, e⟩ => ⟨j, (congrArg k a).trans e⟩⟩

@[simp] theorem mem_prod {t : Family Y} {z} : z ∈ s.prod t ↔ z.1 ∈ s ∧ z.2 ∈ t :=
  ⟨fun ⟨_, e⟩ => e ▸ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, fun ⟨⟨j, a⟩, ⟨k, b⟩⟩ => ⟨fun i => (j i, k i), Prod.ext a b⟩⟩

@[simp] theorem mean_map {k : X → Y} {hk} (f : Y → I.K) : (s.map k hk).mean f = s.mean fun x => f (k x) := rfl

theorem is_expect {r : ∀ i, s.J i → ℝ} (h : ∀ j : I.Seq s.J, I.IsTameRepresentative (fun i => r i (j i)) (f (s.val j))) :
    I.IsTameRepresentative (fun i => 𝔼 j, r i j) (s.mean f) := by
  have p : IsPlot fun j => f (s.val j) := ⟨r, h⟩
  have e := Exists.choose_spec p
  simp only [mean, p, dite_true, ← Fintype.expect_eq_sum_div_card]
  generalize Exists.choose p = r' at e
  have le {i} {r : s.J i → ℝ} {t} (h : ∀ j, |r j| ≤ t) : |𝔼 j, r j| ≤ t :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun j _ => h j)
  obtain ⟨t, tame, -, a⟩ := tame_uniform (e := r') fun j => (e j).tame
  obtain ⟨d, tiny, -, b⟩ := tiny_uniform (e := fun i j => r i j - r' i j) fun j => (h j).tiny_sub (e j)
  exact (tame.of_le (a.mono fun _ => le)).is.of_near tiny (b.mono fun _ k => by simpa only [Finset.expect_sub_distrib] using le k)

theorem is_mean {r : ∀ i, s.J i → ℝ} (h : ∀ j : I.Seq s.J, I.IsTameRepresentative (fun i => r i (j i)) (f (s.val j))) :
    I.IsTameRepresentative (fun i => (∑ j, r i j) / Fintype.card (s.J i)) (s.mean f) := by
  simpa only [Fintype.expect_eq_sum_div_card] using s.is_expect h

@[fun_prop] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Internal.mean {F : Y → X → I.K} (h : Internal fun z : Y × X => F z.1 z.2) :
    Internal fun y => s.mean (F y) :=
  ⟨fun p => let ⟨r, e⟩ := h.plot (p.pair s.plot)
    ⟨fun i j => 𝔼 k, r i (j, k), fun j => s.is_expect (r := fun i k => r i (j i, k)) fun k => e fun i => (j i, k i)⟩⟩

@[simp] theorem mean_const (a : I.K) : (s.mean fun _ => a) = a :=
  (s.is_expect (r := fun i _ => a.out i) fun _ => a.is_out).unique a.is_out (by simp)

theorem mean_congr (e : ∀ x ∈ s, f x = g x) : s.mean f = s.mean g :=
  congrArg s.labels.mean (funext fun j => e _ ⟨j, rfl⟩)

theorem mean_add (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    (s.mean fun x => f x + g x) = s.mean f + s.mean g :=
  let ⟨r, a⟩ := hf.plot s.plot; let ⟨r', b⟩ := hg.plot s.plot
  (s.is_expect (r := fun i j => r i j + r' i j) fun j => (a j).add (b j)).unique ((s.is_expect a).add (s.is_expect b))
    (by simp [Finset.expect_add_distrib])

theorem mean_const_mul (a : I.K) (hf : Internal f := by fun_prop) : (s.mean fun x => a * f x) = a * s.mean f :=
  let ⟨r, e⟩ := hf.plot s.plot
  (s.is_expect (r := fun i j => a.out i * r i j) fun j => a.is_out.mul (e j)).unique (a.is_out.mul (s.is_expect e))
    (by simp [Finset.mul_expect])

theorem mean_mul_const (a : I.K) (hf : Internal f := by fun_prop) : (s.mean fun x => f x * a) = s.mean f * a := by
  simpa only [mul_comm] using s.mean_const_mul a hf

theorem mean_div (a : I.K) (hf : Internal f := by fun_prop) : (s.mean fun x => f x / a) = s.mean f / a := by
  simpa only [div_eq_mul_inv] using s.mean_mul_const a⁻¹ hf

theorem mean_neg (hf : Internal f := by fun_prop) : (s.mean fun x => -f x) = -s.mean f := by
  simpa using s.mean_const_mul (-1) hf

theorem mean_sub (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    (s.mean fun x => f x - g x) = s.mean f - s.mean g := by
  simpa only [sub_eq_add_neg, s.mean_neg hg] using s.mean_add hf hg.neg

theorem mean_finset_sum {ι : Type*} (S : Finset ι) {f : ι → X → I.K} (hf : ∀ k, Internal (f k) := by intro; fun_prop) :
    (s.mean fun x => ∑ k ∈ S, f k x) = ∑ k ∈ S, s.mean (f k) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons k S n e => simpa only [Finset.sum_cons, e] using s.mean_add (hf k) (.finset_sum S fun k _ => hf k)

theorem exists_le_mean (f : X → I.K) (hf : Internal f := by fun_prop) : ∃ x ∈ s, f x ≤ s.mean f := by
  obtain ⟨r, e⟩ := hf.plot s.plot
  choose j m using fun i => Finite.exists_min (r i)
  exact ⟨_, ⟨j, rfl⟩, (e j).le (s.is_expect e) (.of_forall fun i => Finset.le_expect Finset.univ_nonempty fun k _ => m i k)⟩

theorem exists_mean_le (f : X → I.K) (hf : Internal f := by fun_prop) : ∃ x ∈ s, s.mean f ≤ f x := by
  simpa [s.mean_neg hf] using s.exists_le_mean _ hf.neg

theorem le_mean (h : ∀ x ∈ s, a ≤ f x) (hf : Internal f := by fun_prop) : a ≤ s.mean f :=
  let ⟨x, m, le⟩ := s.exists_le_mean f; (h x m).trans le

theorem mean_le (h : ∀ x ∈ s, f x ≤ a) (hf : Internal f := by fun_prop) : s.mean f ≤ a :=
  let ⟨x, m, le⟩ := s.exists_mean_le f; le.trans (h x m)

theorem mean_nonneg (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ s.mean f := by
  by_cases p : IsPlot fun j => f (s.val j)
  · exact s.labels.le_mean (fun j _ => h _ ⟨j, rfl⟩) p.internal
  · simp [mean, p]

theorem mean_mono (h : ∀ x ∈ s, f x ≤ g x) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    s.mean f ≤ s.mean g := by
  rw [← sub_nonneg, ← s.mean_sub]
  exact s.mean_nonneg fun x m => sub_nonneg.2 (h x m)

theorem mean_prod (t : Family Y) {F : X × Y → I.K} (h : Internal F := by fun_prop) :
    (s.prod t).mean F = s.mean fun x => t.mean fun y => F (x, y) :=
  let ⟨r, e⟩ := h.plot (s.plot_prod t)
  ((s.prod t).is_expect e).unique (s.is_expect (r := fun i j => 𝔼 k, r i (j, k)) fun j =>
    t.is_expect (r := fun i k => r i (j i, k)) fun k => e fun i => (j i, k i))
    (.of_forall fun i => Finset.expect_product .univ .univ (r i))

theorem mean_comm (t : Family Y) {F : X → Y → I.K} (h : (Internal fun z : X × Y => F z.1 z.2) := by fun_prop) :
    (s.mean fun x => t.mean fun y => F x y) = t.mean fun y => s.mean fun x => F x y :=
  let ⟨r, e⟩ := h.plot (s.plot_prod t)
  (s.is_expect (r := fun i j => 𝔼 k, r i (j, k)) fun j =>
    t.is_expect (r := fun i k => r i (j i, k)) fun k => e fun i => (j i, k i)).unique
  (t.is_expect (r := fun i k => 𝔼 j, r i (j, k)) fun k =>
    s.is_expect (r := fun i j => r i (j, k i)) fun j => e fun i => (j i, k i)) (.of_forall fun _ => Finset.expect_comm ..)

theorem sq_mean_le (f : X → I.K) (hf : Internal f := by fun_prop) : s.mean f ^ 2 ≤ s.mean fun x => f x ^ 2 :=
  let ⟨r, e⟩ := hf.plot s.plot
  ((s.is_expect e).pow 2).le (s.is_expect (r := fun i j => r i j ^ 2) fun j => (e j).pow 2) <|
    .of_forall fun i => by simpa using Finset.expect_mul_sq_le_sq_mul_sq .univ (r i) 1

theorem exists_min (f : X → I.K) (hf : Internal f := by fun_prop) : ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  obtain ⟨r, e⟩ := hf.plot s.plot
  choose j m using fun i => Finite.exists_min (r i)
  exact ⟨_, ⟨j, rfl⟩, fun _ ⟨k, h⟩ => h ▸ (e j).le (e k) (.of_forall fun i => m i _)⟩

theorem exists_max (f : X → I.K) (hf : Internal f := by fun_prop) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  simpa using s.exists_min _ hf.neg

theorem exists_retract [Discrete X] : ∃ r : X → I.Seq s.J, Internal r ∧ ∀ x ∈ s, s.val (r x) = x := by
  obtain ⟨_, o, h, inj⟩ := Discrete.out (I := I) (X := X)
  obtain ⟨a, e⟩ := h.plot s.plot
  refine ⟨_, (h.map fun i => Function.invFun (a i)).internal, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact inj _ _ (((e _).and (e j)).mono fun i k => k.1.trans (Function.invFun_eq ⟨_, k.2.symm⟩))

theorem choice [Discrete X] (t : Family Y) (P : X → Y → Prop) (F : X → Y → I.K) (h : ∀ x ∈ s, ∃ y ∈ t, P x y ∧ F x y ≤ 0)
    (hP : (InternalSet fun z : X × Y => P z.1 z.2) := by fun_prop) (hF : (Internal fun z : X × Y => F z.1 z.2) := by fun_prop) :
    ∃ k : X → Y, Internal k ∧ ∀ x ∈ s, k x ∈ t ∧ P x (k x) ∧ F x (k x) ≤ 0 := by
  obtain ⟨ρ, hρ, back⟩ := s.exists_retract
  obtain ⟨Q, q⟩ := hP.plot (s.plot_prod t)
  obtain ⟨r, e⟩ := hF.plot (s.plot_prod t)
  have (i : I) (j) : ∃ m, ∀ k, Q i (j, k) → Q i (j, m) ∧ r i (j, m) ≤ r i (j, k) := by
    by_cases! n : ∀ k, ¬Q i (j, k)
    · simp [n]
    · obtain ⟨m, a, b⟩ := Set.exists_min_image {k | Q i (j, k)} (fun k => r i (j, k)) (Set.toFinite _) n
      exact ⟨m, fun k h => ⟨a, b k h⟩⟩
  choose m best using this
  refine ⟨_, t.plot.internal.comp (hρ.indexed.map m).internal, fun x mem => ⟨⟨_, rfl⟩, ?_⟩⟩
  obtain ⟨_, ⟨k, rfl⟩, a, b⟩ := h (s.val (ρ x)) ⟨_, rfl⟩
  have c := ((q fun i => (ρ x i, k i)).1 a).mono fun i => best i _ _
  suffices P (s.val (ρ x)) (t.val fun i => m i (ρ x i)) ∧ F (s.val (ρ x)) (t.val fun i => m i (ρ x i)) ≤ 0 by
    rwa [back x mem] at this
  exact ⟨(q fun i => (ρ x i, m i (ρ x i))).2 (c.mono fun _ => And.left),
    ((e fun i => (ρ x i, m i (ρ x i))).le (e fun i => (ρ x i, k i)) (c.mono fun _ => And.right)).trans b⟩

private theorem exists_unit (I : Index) : ∃ t : Family I.K, ∀ x, x ∈ t ↔ x ∈ Set.Icc 0 1 := by
  have le (i) (j : Fin (⌊I.U i⌋₊ + 1)) : (j : ℕ) / I.U i ≤ 1 :=
    (div_le_one (I.U_pos i)).2 ((Nat.le_floor_iff (I.U_pos i).le).1 j.is_le)
  have pos (i) (j : ℕ) : 0 ≤ j / I.U i := div_nonneg j.cast_nonneg (I.U_pos i).le
  have e (j : ∀ i, Fin (⌊I.U i⌋₊ + 1)) : I.Tame fun i => (j i : ℕ) / I.U i :=
    (I.tame_const 1).of_le (.of_forall fun i => (abs_of_nonneg (pos i _)).trans_le (le i _))
  refine ⟨⟨fun i => Fin (⌊I.U i⌋₊ + 1), fun j => I.st fun i => (j i : ℕ) / I.U i, fun i j => (j : ℕ) / I.U i, fun j => (e j).is⟩,
    fun x => ⟨?_, fun ⟨a, b⟩ => ⟨fun i => ⟨min ⌊x.out i * I.U i⌋₊ ⌊I.U i⌋₊, by omega⟩, IsTameRepresentative.eq ?_⟩⟩⟩
  · rintro ⟨j, rfl⟩
    exact ⟨I.is_zero.le (e j).is (.of_forall fun i => pos i _), (e j).is.le I.is_one (.of_forall fun i => le i _)⟩
  · simpa [b, min_div_div_right (I.U_pos _).le] using (x.is_out.floor_div a).min (I.is_one.floor_div zero_le_one)

theorem exists_Icc (h : a ≤ b) : ∃ t : Family I.K, ∀ x, x ∈ t ↔ a ≤ x ∧ x ≤ b := by
  obtain ⟨t, e⟩ := exists_unit I
  refine ⟨t.map fun θ => a + θ * (b - a), fun x => ?_⟩
  simp only [← Set.mem_Icc, ← segment_eq_Icc h, segment_eq_image', mem_map, e, Set.mem_image, smul_eq_mul]

theorem tame_share (t : ∀ i, Finset (s.J i)) : I.Tame fun i => (t i).card / Fintype.card (s.J i) :=
  (I.tame_const 1).of_le <| .of_forall fun i => (abs_of_nonneg (by positivity)).trans_le <|
    div_le_one_of_le₀ (Nat.cast_le.2 (t i).card_le_univ) (by positivity)

private theorem markov_at {α : Type} [Fintype α] (r : α → ℝ) (a : ℝ) :
    ({j | a < |r j|} : Finset α).card / Fintype.card α * a ≤ 𝔼 j, |r j| := by
  rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← nsmul_eq_mul]
  gcongr
  exact (Finset.card_nsmul_le_sum _ _ _ fun j h => (Finset.mem_filter.1 h).2.le).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

theorem most_of_forall (h : ∀ x ∈ s, P x) : s.Most 0 P :=
  ⟨fun _ => ∅, by simpa using I.is_zero.eq.le, fun j _ => h _ ⟨j, rfl⟩⟩

theorem markov (pos : ∀ x ∈ s, 0 ≤ f x) (ha : 0 < a) (h : s.mean f ≤ ε * a) (hf : Internal f := by fun_prop) :
    s.Most ε fun x => f x ≤ a := by
  obtain ⟨r, e⟩ := hf.plot s.plot
  have e (j) : I.IsTameRepresentative (fun i => |r i (j i)|) (f (s.val j)) := abs_of_nonneg (pos _ ⟨j, rfl⟩) ▸ (e j).abs
  refine ⟨fun i => {j | a.out i < |r i j|}, le_of_mul_le_mul_right (le_trans ?_ h) ha, fun j k => (e j).le a.is_out (by simpa using k)⟩
  exact ((s.tame_share _).is.mul a.is_out).le (s.is_expect (r := fun i j => |r i j|) e) (.of_forall fun _ => markov_at _ _)

variable {s}

theorem Most.nonneg (h : s.Most ε P) : 0 ≤ ε :=
  let ⟨t, le, _⟩ := h; (I.is_zero.le (s.tame_share t).is (.of_forall fun _ => by positivity)).trans le

theorem Most.mono (h : s.Most ε P) (imp : ∀ x ∈ s, P x → Q x) : s.Most ε Q :=
  let ⟨t, le, k⟩ := h; ⟨t, le, fun j n => imp _ ⟨j, rfl⟩ (k j n)⟩

theorem Most.of_le (h : s.Most ε P) (le : ε ≤ ε') : s.Most ε' P := let ⟨t, a, k⟩ := h; ⟨t, a.trans le, k⟩

theorem Most.and (h : s.Most ε P) (k : s.Most ε' Q) : s.Most (ε + ε') fun x => P x ∧ Q x := by
  classical
  obtain ⟨t, a, h⟩ := h
  obtain ⟨u, b, k⟩ := k
  refine ⟨fun i => t i ∪ u i, le_trans ?_ (add_le_add a b), fun j n => ?_⟩
  · refine (s.tame_share _).is.le ((s.tame_share t).is.add (s.tame_share u).is) (.of_forall fun i => ?_)
    rw [← add_div, ← Nat.cast_add]
    gcongr
    exact Finset.card_union_le _ _
  · simp only [Finset.mem_union, not_or, eventually_and] at n
    exact ⟨h j n.1, k j n.2⟩

theorem Most.mean_le (h : s.Most ε fun x => f x ≤ a) (hb : 0 ≤ b) (le : ∀ x ∈ s, f x ≤ a + b)
    (hf : Internal f := by fun_prop) : s.mean f ≤ a + ε * b := by
  classical
  obtain ⟨t, small, k⟩ := h
  have e (j : I.Seq s.J) : I.Tame fun i => if j i ∈ t i then 1 else 0 :=
    (I.tame_const 1).of_le (.of_forall fun _ => by split_ifs <;> simp)
  let χ (j : I.Seq s.J) := I.st fun i => if j i ∈ t i then 1 else 0
  have hχ : Internal χ := Plots.IsPlot.internal ⟨fun i j => if j ∈ t i then 1 else 0, fun j => (e j).is⟩
  have mean : I.IsTameRepresentative (fun i => (∑ j : s.J i, if j ∈ t i then 1 else 0) / Fintype.card (s.J i)) (s.labels.mean χ) :=
    s.labels.is_mean fun j => (e j).is
  have : s.mean f ≤ s.labels.mean fun j => a + χ j * b := by
    refine s.labels.mean_mono (fun j _ => ?_) (hf.comp s.plot.internal)
    rcases I.𝒰.em fun i => j i ∈ t i with m | m
    · rw [show χ j = 1 from (e j).is.unique I.is_one (by simpa using m), one_mul]
      exact le _ ⟨j, rfl⟩
    · rw [show χ j = 0 from (e j).is.unique I.is_zero (by simpa using m), zero_mul, add_zero]
      exact k j m
  rw [mean_add _, mean_const, mean_mul_const _ _, mean.unique (s.tame_share t).is (by simp)] at this
  exact this.trans (by gcongr)

theorem Most.exists (h : s.Most ε P) (lt : ε < 1) : ∃ x ∈ s, P x := by
  by_contra! n
  have := Most.mean_le (f := fun _ => 1) (a := 0) (h.mono fun x m k => (n x m k).elim) zero_le_one (by simp)
  exact lt.not_ge (by simpa using this)

variable (s)

def ae : Filter X where
  sets := {S | s.Most 0 (· ∈ S)}
  univ_sets := s.most_of_forall fun _ _ => trivial
  sets_of_superset h le := h.mono fun _ _ k => le k
  inter_sets h k := (h.and k).of_le (add_zero _).le

theorem ae_iff : (∀ᶠ x in s.ae, P x) ↔ s.Most 0 P := .rfl
theorem ae_mem : ∀ᶠ x in s.ae, x ∈ s := s.most_of_forall fun _ h => h

instance instNeBot : s.ae.NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (Most.exists h one_pos).imp fun _ => And.right

theorem ae_eq_zero (pos : ∀ x ∈ s, 0 ≤ f x) (h : s.mean f ≤ 0) (hf : Internal f := by fun_prop) :
    ∀ᶠ x in s.ae, f x = 0 := by
  obtain ⟨r, e⟩ := hf.plot s.plot
  have k (j) : I.IsTameRepresentative (fun i => |r i (j i)|) (f (s.val j)) := abs_of_nonneg (pos _ ⟨j, rfl⟩) ▸ (e j).abs
  obtain ⟨d, tiny, p, le⟩ := ((s.is_expect (r := fun i j => |r i j|) k).le_iff I.is_zero).1 h
  refine ⟨fun i => {j | √(d i) < |r i j|}, (s.tame_share _).is.le (is_zero_iff.2 tiny.sqrt) (.of_forall fun i => ?_),
    fun j n => (e j).eq.symm.trans (is_zero_iff.2 (tiny.sqrt.of_le (by simpa using n))).eq⟩
  refine le_of_mul_le_mul_right ((markov_at _ _).trans ?_) (Real.sqrt_pos.2 (p i))
  simpa [(p i).le] using le i

theorem mean_mono_ae (h : ∀ᶠ x in s.ae, f x ≤ g x) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    s.mean f ≤ s.mean g := by
  obtain ⟨x, -, m⟩ := s.exists_max fun x => f x - g x
  simpa [s.mean_sub hf hg] using Most.mean_le (Most.mono h fun _ _ => sub_nonpos.2) (abs_nonneg (f x - g x))
    fun y k => (m y k).trans (by simp [le_abs_self])

theorem mean_congr_ae (h : ∀ᶠ x in s.ae, f x = g x) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    s.mean f = s.mean g :=
  (s.mean_mono_ae (h.mono fun _ => Eq.le)).antisymm (s.mean_mono_ae (h.mono fun _ => Eq.ge))

variable {s} in
theorem Most.mp (h : s.Most ε P) (k : ∀ᶠ x in s.ae, P x → Q x) : s.Most ε Q :=
  ((h.and k).mono fun _ _ k => k.2 k.1).of_le (add_zero _).le

end Family

theorem Internal.convexOn {f : I.K → I.K} (hf : Internal f) {S : Set I.K} (hS : Convex I.K S)
    (h : ∀ x t, 0 < t → x - t ∈ S → x + t ∈ S → 2 * f x ≤ f (x - t) + f (x + t)) : ConvexOn I.K S f := by
  refine LinearOrder.convexOn_of_lt hS fun x hx y hy lt a b ha hb sum => le_of_forall_pos_le_add fun ε pos => ?_
  have d := sub_pos.2 lt
  obtain ⟨m, hm⟩ : ∃ m, f y = f x + m * (y - x) := ⟨(f y - f x) / (y - x), by field⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, ε = c * (a * b * (y - x) ^ 2) := ⟨ε / (a * b * (y - x) ^ 2), by positivity, by field⟩
  obtain ⟨s, e⟩ := Family.exists_Icc lt.le
  obtain ⟨z, hz, max⟩ := s.exists_max fun z => f z - f x - m * (z - x) + c * ((z - x) * (z - y))
  simp only [e] at hz max
  have edge : z = x ∨ z = y := by
    by_contra! n
    obtain ⟨t, ht, l, r⟩ : ∃ t > 0, x ≤ z - t ∧ z + t ≤ y := ⟨min (z - x) (y - z), by grind⟩
    have l : x ≤ z - t ∧ z - t ≤ y := ⟨l, by linarith⟩
    have r : x ≤ z + t ∧ z + t ≤ y := ⟨by linarith, r⟩
    linarith [max _ l, max _ r, h z t ht (hS.ordConnected.out hx hy l) (hS.ordConnected.out hx hy r), mul_pos hc (mul_pos ht ht)]
  obtain rfl : a = 1 - b := by linarith
  have := max ((1 - b) * x + b * y) ⟨by nlinarith, by nlinarith⟩
  simp only [smul_eq_mul, hm]
  rcases edge with rfl | rfl <;> linarith

end FiniteCoverTheory.DivisibilityMarkings
