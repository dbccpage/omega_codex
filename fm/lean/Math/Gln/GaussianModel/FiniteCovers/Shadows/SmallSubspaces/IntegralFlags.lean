import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations _root_.GaussianFoundations.Flag GaussianFoundations.Nullstellensatz Finset Filter Topology MeasureTheory
variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] {n a b : ℕ} {X Y N M : ℕ → α}

structure Steps (n : ℕ) (X : ℕ → α) : Prop where
  anti : Antitone X
  top : X 0 = ⊤
  bot {j} : n < j → X j = ⊥

theorem Steps.map (h : Steps n X) (f : α → β) (m : Monotone f) (t : f ⊤ = ⊤) (b : f ⊥ = ⊥) : Steps n fun j => f (X j) :=
  ⟨m.comp_antitone h.anti, by rw [h.top, t], fun l => by rw [h.bot l, b]⟩

theorem Steps.lax {K K' : Lin} {X : ℕ → K.Sub Unit} (h : Steps n X) (f : Lax K K') : Steps n fun j => f (X j) :=
  h.map (f ·) (fun _ _ => f.mono) (by simp) (by simp)

def cumulativeSteps (n : ℕ) (X : ℕ → α) (j : ℕ) : α := if j = 0 then ⊤ else (Icc j n).sup X

theorem steps_cumulativeSteps (n) (X : ℕ → α) : Steps n (cumulativeSteps n X) :=
  ⟨fun i j l => by unfold cumulativeSteps; split_ifs; exacts [le_rfl, by omega, le_top, sup_mono (Icc_subset_Icc_left l)], by simp [cumulativeSteps],
    fun l => by simp [cumulativeSteps, l, Nat.ne_zero_of_lt l]⟩

theorem cumulativeSteps_eq (h : Antitone X) {j} (t : j = 0 → X 0 = ⊤) (l : j ≤ n) : cumulativeSteps n X j = X j := by
  unfold cumulativeSteps; split
  · simp_all
  · exact le_antisymm (Finset.sup_le fun _ m => h (mem_Icc.1 m).1) (le_sup (by simpa))

theorem Steps.cumulativeSteps_eq (h : Steps n X) : cumulativeSteps n X = X :=
  funext fun j => (le_or_gt j n).elim (Shadows.cumulativeSteps_eq h.anti fun _ => h.top) fun l => by rw [h.bot l, (steps_cumulativeSteps n X).bot l]

def prodStep (a b : ℕ) (N M : ℕ → α) (u : ℕ) : α := {p ∈ range (a + 1) ×ˢ range (b + 1) | u ≤ p.1 * p.2}.sup fun p => N p.1 ⊓ M p.2

theorem Steps.le_prodStep (h : Steps a N) (k : Steps b M) {u i j} (l : u ≤ i * j) : N i ⊓ M j ≤ prodStep a b N M u := by
  obtain x | x := lt_or_ge a i; · simp [h.bot x]
  obtain y | y := lt_or_ge b j; · simp [k.bot y]
  exact le_sup_of_le (b := (i, j)) (by grind) le_rfl

theorem Steps.prodStep (h : Steps a N) (k : Steps b M) : Steps (a * b) (prodStep a b N M) :=
  ⟨fun _ _ l => sup_mono (by grind), by simpa [h.top, k.top] using h.le_prodStep k (i := 0) (j := 0) le_rfl, fun l => by
    simp only [Shadows.prodStep, Finset.sup_eq_bot_iff, mem_filter, mem_product, mem_range_succ_iff]
    exact fun _ m => absurd (m.2.trans (Nat.mul_le_mul m.1.1 m.1.2)) l.not_ge⟩

variable [RankLattice α] [RankLattice β] {y z : GaussianFoundations.Flag α} {ε c c' : ℝ}

theorem Steps.of_emb {K K' : Lin} [Ranked K] [Ranked K'] {X : ℕ → K.Sub Unit} {Y} (h : Steps n Y) (f : Emb K K') (e : ∀ j, f (X j) = Y j) : Steps n X :=
  ⟨fun _ _ l => f.le_iff.1 (by simpa only [e] using h.anti l), f.eq_iff.1 (by simp [e, h.top]), fun l => f.eq_iff.1 (by simp [e, h.bot l])⟩

theorem dist_finsetSup {γ : Type*} {s : Finset γ} {X Y : γ → α} (h : ∀ j ∈ s, dist (X j) (Y j) ≤ ε) : dist (s.sup X) (s.sup Y) ≤ s.card * ε := by
  induction s using cons_induction with
  | empty => simp
  | cons j s _ ih => grw [sup_cons, sup_cons, dist_sup_sup, ih (by grind), h j (by simp), card_cons]; push_cast; linarith

theorem dist_cumulativeSteps (h : ∀ j ≤ n, dist (X j) (Y j) ≤ ε) (j) : dist (cumulativeSteps n X j) (cumulativeSteps n Y j) ≤ n * ε := by
  have := dist_nonneg.trans (h 0 n.zero_le)
  unfold cumulativeSteps; split
  · rw [dist_self]; positivity
  · grw [dist_finsetSup fun j m => h j (mem_Icc.1 m).2]; gcongr; rw [Nat.card_Icc]; omega

def score (n : ℕ) (X : ℕ → α) (Z : α) : ℝ := ∑ u ∈ Icc 1 n, rk (X u ⊓ Z)

theorem integralFlag_score_nonneg (n) (X : ℕ → α) (Z) : 0 ≤ score n X Z := sum_nonneg fun _ _ => rk_nonneg _

theorem score_le_mul_rank (n) (X : ℕ → α) (Z) : score n X Z ≤ n * rk Z := by grw [score, inf_le_right]; simp

theorem monotone_score (n) (X : ℕ → α) : Monotone (score n X) := fun _ _ l => by unfold score; gcongr

@[simp] theorem score_bot_eq_zero (n) (X : ℕ → α) : score n X ⊥ = 0 := by simp [score]

theorem functional_le_add_error (h : ∀ j ≤ n, dist (X j) (Y j) ≤ ε) (Z) : score n X Z ≤ score n Y Z + n * ε := by
  refine (sum_le_sum (g := fun j => rk (Y j ⊓ Z) + ε) fun j m => ?_).trans (by simp [score, sum_add_distrib])
  grw [← h j (mem_Icc.1 m).2, ← excess_le_dist₂, ← excess_inf_right_le _ _ Z]; exact rk_le_rk_add_excess ..

theorem score_le_add_mul_excess (n) (X : ℕ → α) (Z Z') : score n X Z ≤ score n X Z' + n * exc Z Z' := by
  have (j : ℕ) : rk (X j ⊓ Z) ≤ rk (X j ⊓ Z') + exc Z Z' := by grw [← excess_inf_right_le _ _ (X j)]; simp only [inf_comm (X j), rk_le_rk_add_excess]
  grw [score, this]; simp [score, sum_add_distrib]

@[simp] theorem score_map_embedding {K K' : Lin} [Ranked K] [Ranked K'] (f : Emb K K') (n) (X : ℕ → K.Sub Unit) (Z) : score n (fun j => f (X j)) (f Z) = score n X Z := by
  simp only [score, ← Hom.map_inf, f.rk_eq]

theorem integrates_ceil {g : ℕ → ℝ} (z : g 0 = 0) (h : ∀ j > n, g j = 0) : Integrates (fun t => g ⌈t⌉₊) (∑ j ∈ Icc 1 n, g j) := by
  refine (Integrates.sum _ (f := fun j : ℕ => (Set.Ioc (j - 1 : ℝ) j).indicator fun _ => g j) fun j =>
    ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc, by simp⟩).congr (fun t => ?_) rfl
  rw [sum_congr rfl (g := fun j => if ⌈t⌉₊ = j then g j else 0), sum_ite_eq]; · grind
  intro j m; have l := (mem_Icc.1 m).1
  simp [Set.indicator_apply, Nat.ceil_eq_iff (Nat.ne_zero_of_lt l), Nat.cast_sub l]

theorem sum_steps_le {f : α → ℝ} (h : Integrates (fun t => f (y t) - if t ≤ 0 then f ⊤ else 0) c) (m : Monotone f) (z : f ⊥ = 0) (top : y 0 = ⊤) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f (y j) ≤ c ∧ (y (n + 1) = ⊥ → c ≤ ∑ j ∈ Icc 1 n, f (y j) + f ⊤) := by
  have low {t} (l : t ≤ 0) : y t = ⊤ := top_unique (top ▸ y.antitone l)
  constructor
  · refine le_trans (sum_le_sum (by grind)) ((integrates_ceil (n := n) (g := fun j => if j ∈ Icc 1 n then f (y j) else 0) (by simp) (by grind)).le h fun t => ?_)
    obtain l | l := le_or_gt t 0; · simp [l, low l, Nat.ceil_eq_zero.2 l]
    simp only [l.not_ge, ite_false, sub_zero]; split; exacts [m (y.antitone (Nat.le_ceil t)), z ▸ m bot_le]
  · refine fun b => (h.le (integrates_ceil (n := n + 1) (g := fun j => if j = 0 then 0 else f (y (j - 1))) (by simp) fun j l => ?_) fun t => ?_).trans ?_
    · simp [le_bot_iff.1 (b ▸ y.antitone (le_sub_iff_add_le.2 (by exact_mod_cast l)) : y (j - 1) ≤ ⊥), z]
    · obtain l | l := le_or_gt t 0; · simp [l, low l]
      simpa [l.not_ge] using m (y.antitone (by linarith [Nat.ceil_lt_add_one l.le]))
    · simp [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ', top, add_comm]

structure IsCeilStepFlag (n : ℕ) (X : ℕ → α) (y : GaussianFoundations.Flag α) : Prop extends Steps n X where
  eq (t) : y t = X ⌈t⌉₊

theorem Steps.exists_flag (h : Steps n X) : ∃ y, IsCeilStepFlag n X y := by
  refine ⟨ofSteps (fun t => X ⌈t⌉₊) (.of_bounded (h.anti.comp_monotone Nat.ceil_mono) (a := 0) (b := n + 1) (by simp [h.top])
    (h.bot (Nat.lt_ceil.2 (by simp)))) fun t => tendsto_nhds_of_eventually_eq ?_, h, fun _ => rfl⟩
  filter_upwards [tendsto_pure.1 ((tendsto_ceil_left_pure_ceil t).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self))] with s e
  simp only [← Int.ceil_toNat, e]

namespace IsCeilStepFlag
variable (h : IsCeilStepFlag n X y)
include h

protected theorem map (f : Map α β) : IsCeilStepFlag n (fun j => f (X j)) (y.map f) := ⟨h.toSteps.map f f.mono' (by simp) (by simp), by simp [h.eq]⟩

theorem lawSupportedIn_Icc_of_steps : y.LawSupportedIn (.Icc 0 n) := lawSupportedIn_Icc_iff.2 ⟨by simp [h.eq, h.top], fun t l => (h.eq t).trans (h.bot (Nat.lt_ceil.2 l))⟩

theorem integrates (f : α → ℝ) (z : f ⊥ = 0) : Integrates (fun t => f (y t) - if t ≤ 0 then f ⊤ else 0) (∑ j ∈ Icc 1 n, f (X j)) :=
  (integrates_ceil (n := n) (g := fun j => f (X j) - if j = 0 then f ⊤ else 0) (by simp [h.top]) fun j l => by simp [h.bot l, z, Nat.ne_zero_of_lt l]).congr
    (by simp [h.eq]) (sum_congr rfl (by grind))

theorem meanOn (Z) : y.meanOn Z = score n X Z := (integrates_meanOn y Z).unique (h.integrates (rk <| · ⊓ Z) (by simp)) (by simp)

theorem pair (z : GaussianFoundations.Flag α) : pair z y = ∑ j ∈ Icc 1 n, z.meanOn (X j) := (integrates_pair z y).unique (h.integrates _ z.meanOn_bot) (by simp)

theorem times (k : IsCeilStepFlag b M z) (p : 0 < c) (q : 0 < c') : ∃ w, IsCeilStepFlag (n * b) (prodStep n b X M) w ∧ times (c • y) (c' • z) = (c * c') • w := by
  obtain ⟨w, s⟩ := (h.prodStep k.toSteps).exists_flag
  suffices l : IsLeast {w : GaussianFoundations.Flag α | ∀ a ≥ 0, ∀ b ≥ 0, (c • y) a ⊓ (c' • z) b ≤ w (a * b)} ((c * c') • w) from
    ⟨w, s, IsLeast.unique (Classical.epsilon_spec ⟨_, l⟩) l⟩
  refine ⟨fun a a0 b b0 => ?_, fun v l t => ?_⟩
  · simp only [Flag.smul_apply, p, q, mul_pos p q, h.eq, k.eq, s.eq]
    refine h.le_prodStep k.toSteps (Nat.ceil_le.2 ?_)
    push_cast; grw [← Nat.le_ceil, ← Nat.le_ceil]; exact le_of_eq (by ring)
  · simp only [Flag.smul_apply, mul_pos p q, s.eq]
    refine Finset.sup_le fun i m => le_trans ?_ ((l (c * i.1) (by positivity) (c' * i.2) (by positivity)).trans (v.antitone ?_))
    · simp [Flag.smul_apply, p, q, p.ne', q.ne', h.eq, k.eq]
    · have := Nat.ceil_le.1 (mem_filter.1 m).2
      push_cast at this; field_simp at this; linarith

end IsCeilStepFlag

def powerStep {K : Lin} [Sited K] (P : Spins) (n : ℕ) (X : ℕ → K.Sub Unit) : ℕ → ℕ → K.Sub Unit
  | 0 => fun u => if u ≤ 1 then ⊤ else ⊥
  | d + 1 => prodStep (n ^ d) n (powerStep P n X d) fun j => P.copy d (X j)

theorem map_powerStep {K K' : Lin} [Sited K] [Sited K'] (f : Galois.SitedFieldEmbedding K K') (P n X d u) : f (powerStep P n X d u) = powerStep P n (fun j => f (X j)) d u := by
  induction d generalizing u with
  | zero => simp only [powerStep]; split <;> simp
  | succ d ih => simp [powerStep, prodStep, ih]

theorem IsCeilStepFlag.power {K : Lin} [Sited K] {X : ℕ → K.Sub Unit} {y} (h : IsCeilStepFlag n X y) (P : Spins) (p : 0 < c) :
    ∀ d, ∃ w, IsCeilStepFlag (n ^ d) (powerStep P n X d) w ∧ P.statePower (c • y) d = c ^ d • w
  | 0 => ⟨.const 1, ⟨⟨fun i j l => by simp only [powerStep]; split_ifs <;> first | omega | simp, rfl, by simp +contextual [powerStep]⟩,
      by simp [powerStep, const_apply]⟩, by simp [Spins.statePower]⟩
  | d + 1 => by
    obtain ⟨w, s, e⟩ := h.power P p d
    rw [Spins.statePower, e, img, Flag.map_smul, pow_succ c]; exact s.times (h.map (.ofEmb (P.copy d))) (pow_pos p d) p

end FiniteCoverTheory.Shadows
