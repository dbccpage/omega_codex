import DistanceToACommonAccount

/-!
# Balanced tables on graphs without a `K₅` minor (target 043, continued)

The distance from a balanced table to the nearest common account is the largest distance on a cycle,
for every balanced table on a graph, exactly when the graph has no `K₅` minor.

The main step is about a signed multigraph: each edge asks for equal or for different values at its
ends. If every closed walk that returns to the opposite value has length at least one, some
distribution on the assignments misses each edge with probability at most its length. The argument
takes a smallest system for which this fails. Sections 1 to 3 find three assignments and three
closed walks in it that cross in a fixed pattern (the method of Lehman's theorem on minimal
nonideal clutters). Sections 4 to 6 turn that pattern into a `K₅` minor, close to Schrijver's short
proof of Guenin's theorem. Section 7 is the induction over the edges, section 8 the result for
tables.
-/

set_option linter.unusedSectionVars false

open Finset Relation

namespace CommonAccount

/-! ## 1. Lengths, covers, and a vertex without a cover -/

section Clutter

variable {E S : Type} [Fintype E] [DecidableEq E] [Fintype S]

/-- One on `B` and zero elsewhere. -/
def chi (B : Finset E) (g : E) : ℚ := if g ∈ B then 1 else 0

theorem sum_chi (C B : Finset E) : ∑ g ∈ C, chi B g = ((C ∩ B).card : ℚ) := by
  simp [chi, Finset.sum_ite_mem]

theorem chi_nonneg (B : Finset E) (g : E) : 0 ≤ chi B g := by unfold chi; split_ifs <;> norm_num

/-- Nonnegative lengths with which every member of `F` has length at least one. -/
structure Feasible (F : Finset (Finset E)) (w : E → ℚ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  long : ∀ C ∈ F, 1 ≤ ∑ e ∈ C, w e

/-- Some distribution on `S` hits each `e` with probability at most `w e`. -/
def Covered (B : S → Finset E) (w : E → ℚ) : Prop :=
  ∃ μ : S → ℚ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧ ∀ e, ∑ s, μ s * chi (B s) e ≤ w e

theorem Covered.mono {B : S → Finset E} {w w' : E → ℚ} (h : Covered B w) (hw : ∀ e, w e ≤ w' e) :
    Covered B w' := by
  obtain ⟨μ, h0, h1, h2⟩ := h
  exact ⟨μ, h0, h1, fun e => (h2 e).trans (hw e)⟩

theorem Covered.mix {B : S → Finset E} {w w' z : E → ℚ} (h : Covered B w) (h' : Covered B w')
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hz : ∀ e, z e = a * w e + b * w' e) :
    Covered B z := by
  obtain ⟨μ, h0, h1, h2⟩ := h
  obtain ⟨ν, g0, g1, g2⟩ := h'
  refine ⟨fun s => a * μ s + b * ν s, fun s => add_nonneg (mul_nonneg ha (h0 s)) (mul_nonneg hb (g0 s)),
    ?_, fun e => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, g1]; linarith
  · have : ∑ s, (a * μ s + b * ν s) * chi (B s) e
        = a * ∑ s, μ s * chi (B s) e + b * ∑ s, ν s * chi (B s) e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, hz]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 e) ha) (mul_le_mul_of_nonneg_left (g2 e) hb)

/-- The members of `F` of length exactly one. -/
def tight (F : Finset (Finset E)) (w : E → ℚ) : Finset (Finset E) :=
  F.filter fun C => ∑ e ∈ C, w e = 1

theorem mem_tight {F : Finset (Finset E)} {w : E → ℚ} {C : Finset E} :
    C ∈ tight F w ↔ C ∈ F ∧ ∑ e ∈ C, w e = 1 := Finset.mem_filter

/-- Only zero has sum zero on every member of `T`. -/
def Full (T : Finset (Finset E)) : Prop :=
  ∀ d : E → ℚ, (∀ C ∈ T, ∑ e ∈ C, d e = 0) → d = 0

/-- Move from `w` in the direction `d` until a new condition becomes an equality. -/
theorem ray {F : Finset (Finset E)} {w d : E → ℚ} (hw : Feasible F w) (hpos : ∀ e, 0 < w e)
    (hd : ∀ C ∈ tight F w, 0 ≤ ∑ e ∈ C, d e) (hneg : ∃ e, d e < 0) :
    ∃ θ : ℚ, 0 < θ ∧ Feasible F (fun e => w e + θ * d e) ∧
      ((∃ e, w e + θ * d e = 0) ∨
        ∃ C ∈ F, ∑ e ∈ C, d e < 0 ∧ ∑ e ∈ C, (w e + θ * d e) = 1) := by
  classical
  let a : E ⊕ Finset E → ℚ := Sum.elim w fun C => ∑ e ∈ C, w e - 1
  let s : E ⊕ Finset E → ℚ := Sum.elim d fun C => ∑ e ∈ C, d e
  let K : Finset (E ⊕ Finset E) := (univ.disjSum F).filter fun g => s g < 0
  have hK : K.Nonempty := by
    obtain ⟨e, he⟩ := hneg
    exact ⟨Sum.inl e, Finset.mem_filter.2 ⟨by simp, he⟩⟩
  have hapos : ∀ g ∈ K, 0 < a g := by
    intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    rcases g with e | C
    · exact hpos e
    · have hC : C ∈ F := by simpa using h1
      have h3 := hw.long C hC
      have h4 : ∑ e ∈ C, w e ≠ 1 := fun h => by
        have := hd C (mem_tight.2 ⟨hC, h⟩)
        simp only [s, Sum.elim_inr] at h2; linarith
      have := lt_of_le_of_ne h3 (Ne.symm h4)
      simp only [a, Sum.elim_inr]; linarith
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image K (fun g => a g / (-s g)) hK
  have hs₀ : s g₀ < 0 := (Finset.mem_filter.1 hg₀).2
  have hθ : 0 < a g₀ / (-s g₀) := div_pos (hapos _ hg₀) (by linarith)
  have hall : ∀ g ∈ univ.disjSum F, 0 ≤ a g + a g₀ / (-s g₀) * s g := by
    intro g hg
    by_cases hs : s g < 0
    · have h1 := hmin g (Finset.mem_filter.2 ⟨hg, hs⟩)
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
    · have h0 : 0 ≤ a g := by
        rcases g with e | C
        · exact (hpos e).le
        · have := hw.long C (by simpa using hg)
          simp only [a, Sum.elim_inr]; linarith
      exact add_nonneg h0 (mul_nonneg hθ.le (not_lt.1 hs))
  have hzero : a g₀ + a g₀ / (-s g₀) * s g₀ = 0 := by
    have : s g₀ ≠ 0 := hs₀.ne
    field_simp; ring
  have hsum : ∀ C : Finset E, ∀ θ : ℚ,
      ∑ e ∈ C, (w e + θ * d e) = ∑ e ∈ C, w e + θ * ∑ e ∈ C, d e := fun C θ => by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨_, hθ, ⟨fun e => hall (Sum.inl e) (by simp), fun C hC => ?_⟩, ?_⟩
  · have := hall (Sum.inr C) (by simpa using hC)
    simp only [a, s, Sum.elim_inr] at this
    rw [hsum]; simp only [a, s]; linarith
  · have hg₀' := (Finset.mem_filter.1 hg₀).1
    rcases hg : g₀ with e | C
    · left; exact ⟨e, by rw [hg] at hzero; exact hzero⟩
    · right
      rw [hg] at hg₀' hs₀ hzero
      refine ⟨C, by simpa using hg₀', hs₀, ?_⟩
      rw [hsum]; simp only [a, s, Sum.elim_inr] at hzero ⊢; linarith

/-- What a smallest system without a cover satisfies. -/
structure Minimal (F : Finset (Finset E)) (B : S → Finset E) : Prop where
  odd : ∀ C ∈ F, ∀ s, Odd (C ∩ B s).card
  contract : ∀ w, Feasible F w → (∃ e, w e = 0) → Covered B w
  delete : ∀ w e, Feasible F w → ∃ t, Covered B (Function.update w e t)
  shape : ∀ T ⊆ F, Full T → (∀ C ∈ T, C ≠ univ) ∧
    ∀ C ∈ T, ∀ C' ∈ T, C ∪ C' = univ → C.card = C'.card

variable {F : Finset (Finset E)} {B : S → Finset E}

/-- Without a cover, lengths that are not fixed by their equalities can be moved to lengths with more
equalities and still no cover. -/
theorem more_tight (hm : Minimal F B) {w : E → ℚ} (hw : Feasible F w) (hn : ¬ Covered B w)
    (hfull : ¬ Full (tight F w)) :
    ∃ z, Feasible F z ∧ ¬ Covered B z ∧ (tight F w).card < (tight F z).card := by
  classical
  by_contra hc
  have hpos : ∀ e, 0 < w e := fun e => lt_of_le_of_ne (hw.nonneg e)
    fun h => hn (hm.contract w hw ⟨e, h.symm⟩)
  unfold Full at hfull; push Not at hfull
  obtain ⟨d, h1, h2⟩ := hfull
  have go : ∀ d : E → ℚ, (∀ C ∈ tight F w, ∑ e ∈ C, d e = 0) → (∃ e, d e < 0) →
      ∃ θ : ℚ, 0 < θ ∧ Covered B fun e => w e + θ * d e := by
    intro d h1 hd
    obtain ⟨θ, h3, h4, h5⟩ := ray hw hpos (fun C hC => (h1 C hC).ge) hd
    refine ⟨θ, h3, ?_⟩
    rcases h5 with h5 | ⟨C, hC, h5, h6⟩
    · exact hm.contract _ h4 h5
    · by_contra hz
      refine hc ⟨_, h4, hz, Finset.card_lt_card ⟨fun D hD => ?_, fun hs => ?_⟩⟩
      · obtain ⟨g1, g2⟩ := mem_tight.1 hD
        refine mem_tight.2 ⟨g1, ?_⟩
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1 D hD, g2, mul_zero, add_zero]
      · rw [h1 C (hs (mem_tight.2 ⟨hC, h6⟩))] at h5
        exact lt_irrefl _ h5
  have h1' : ∀ C ∈ tight F w, ∑ e ∈ C, -d e = 0 := fun C hC => by
    rw [Finset.sum_neg_distrib, h1 C hC, neg_zero]
  by_cases p : ∃ e, d e < 0
  · obtain ⟨θ, t0, t1⟩ := go d h1 p
    by_cases q : ∃ e, -d e < 0
    · obtain ⟨η, s0, s1⟩ := go (fun e => -d e) h1' q
      have h3 : 0 < θ + η := by linarith
      have h4 : θ + η ≠ 0 := h3.ne'
      refine hn (t1.mix s1 (a := η / (θ + η)) (b := θ / (θ + η)) (div_nonneg s0.le h3.le)
        (div_nonneg t0.le h3.le) ?_ fun e => ?_)
      · rw [← add_div, add_comm η θ, div_self h4]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h4]; ring
    · push Not at q
      exact hn (t1.mono fun e => by have := mul_nonneg t0.le (q e); linarith)
  · have q : ∃ e, -d e < 0 := by
      by_contra hq; push Not at p hq
      exact h2 (funext fun e => le_antisymm (neg_nonneg.1 (hq e)) (p e))
    push Not at p
    obtain ⟨η, s0, s1⟩ := go (fun e => -d e) h1' q
    exact hn (s1.mono fun e => by have := mul_nonneg s0.le (p e); linarith)

/-- If some feasible lengths have no cover, some such lengths are fixed by their equalities. -/
theorem exists_vertex (hm : Minimal F B) {w : E → ℚ} (hw : Feasible F w) (hn : ¬ Covered B w) :
    ∃ w, Feasible F w ∧ ¬ Covered B w ∧ Full (tight F w) := by
  have key : ∀ (k : ℕ) (w : E → ℚ), Feasible F w → ¬ Covered B w →
      F.card < (tight F w).card + k → ∃ w, Feasible F w ∧ ¬ Covered B w ∧ Full (tight F w) := by
    intro k
    induction k with
    | zero =>
      intro w _ _ hk
      exact absurd (Finset.card_le_card (Finset.filter_subset _ F)) (not_le.2 hk)
    | succ k ih =>
      intro w hw hn hk
      by_cases hfull : Full (tight F w)
      · exact ⟨w, hw, hn, hfull⟩
      · obtain ⟨z, h1, h2, h3⟩ := more_tight hm hw hn hfull
        exact ih z h1 h2 (by omega)
  exact key (F.card + 1) w hw hn (by omega)

/-- On a tight member a cover is exact, and each choice that it uses hits it once. -/
theorem cover_tight (hodd : ∀ C ∈ F, ∀ s, Odd (C ∩ B s).card) {w : E → ℚ} {C : Finset E}
    (hC : C ∈ tight F w) {μ : S → ℚ} (h0 : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    (h2 : ∀ e ∈ C, ∑ s, μ s * chi (B s) e ≤ w e) :
    (∀ s, μ s ≠ 0 → (C ∩ B s).card = 1) ∧ ∀ e ∈ C, ∑ s, μ s * chi (B s) e = w e := by
  obtain ⟨hF, hw⟩ := mem_tight.1 hC
  have e1 : ∑ e ∈ C, ∑ s, μ s * chi (B s) e = ∑ s, μ s * (C ∩ B s).card := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, sum_chi]
  have hge : ∀ s, (1 : ℚ) ≤ (C ∩ B s).card := fun s => by exact_mod_cast (hodd C hF s).pos
  have e2 : ∑ s, μ s ≤ ∑ s, μ s * (C ∩ B s).card :=
    Finset.sum_le_sum fun s _ => le_mul_of_one_le_right (h0 s) (hge s)
  have e3 := Finset.sum_le_sum h2
  rw [e1, hw] at e3
  constructor
  · intro s hs
    have h := (Finset.sum_eq_sum_iff_of_le fun s _ => le_mul_of_one_le_right (h0 s) (hge s)).1
      (le_antisymm e2 (by rw [h1]; exact e3)) s (mem_univ s)
    have : ((C ∩ B s).card : ℚ) = 1 := by
      have := mul_left_cancel₀ hs ((mul_one _).trans h); exact this.symm
    exact_mod_cast this
  · exact (Finset.sum_eq_sum_iff_of_le h2).1 (by rw [e1, hw]; linarith)

end Clutter

/-! ## 2. Tight members of one size -/

section Regular

variable {E S : Type} [Fintype E] [DecidableEq E] [Fintype S]
variable {F : Finset (Finset E)} {B : S → Finset E}

theorem inv_of_one_div {a b : ℚ} (h : 1 / a = 1 / b) : a = b := by
  rw [one_div, one_div] at h; exact inv_injective h

/-- As many members as there are elements, and only zero has sum zero on each of them. -/
structure Base (T M : Finset (Finset E)) : Prop where
  sub : M ⊆ T
  card : M.card = Fintype.card E
  full : Full M

/-- The sums over the members of `M`, as a linear map. -/
def sums (M : Finset (Finset E)) : (E → ℚ) →ₗ[ℚ] (M → ℚ) where
  toFun d C := ∑ e ∈ C.1, d e
  map_add' d d' := by funext C; simp [Finset.sum_add_distrib]
  map_smul' a d := by funext C; simp [Finset.mul_sum]

theorem sums_injective {M : Finset (Finset E)} (h : Full M) : Function.Injective (sums M) := by
  rw [injective_iff_map_eq_zero]
  exact fun d hd => h d fun C hC => congrFun hd ⟨C, hC⟩

/-- In a base there is a vector with sum one on one member and zero on the others. -/
theorem Base.dual {T M : Finset (Finset E)} (h : Base T M) {C : Finset E} (hC : C ∈ M) :
    ∃ N : E → ℚ, ∑ e ∈ C, N e = 1 ∧ ∀ D ∈ M, D ≠ C → ∑ e ∈ D, N e = 0 := by
  have h1 : Function.Surjective (sums M) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (sums_injective h.full)
    simp [h.card]
  obtain ⟨N, hN⟩ := h1 (Pi.single ⟨C, hC⟩ 1)
  refine ⟨N, ?_, fun D hD hne => ?_⟩
  · have := congrFun hN ⟨C, hC⟩; simpa [sums] using this
  · have := congrFun hN ⟨D, hD⟩
    rw [Pi.single_eq_of_ne (fun h => hne (congrArg Subtype.val h))] at this
    exact this

theorem exists_base {T : Finset (Finset E)} (h : Full T) : ∃ M, Base T M := by
  classical
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image (T.powerset.filter fun M => Full M) Finset.card
    ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset_self T, h⟩⟩
  obtain ⟨hMT, hMf⟩ := Finset.mem_filter.1 hM
  rw [Finset.mem_powerset] at hMT
  refine ⟨M, hMT, le_antisymm ?_ ?_, hMf⟩
  · -- each member is needed
    have h1 : ∀ C : M, ∃ d : E → ℚ, (∀ D ∈ M, D ≠ C.1 → ∑ e ∈ D, d e = 0) ∧ ∑ e ∈ C.1, d e ≠ 0 := by
      intro C
      have h2 : ¬ Full (M.erase C.1) := fun hf => by
        have := hmin _ (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hMT), hf⟩)
        rw [Finset.card_erase_of_mem C.2] at this
        have := Finset.card_pos.2 ⟨C.1, C.2⟩
        omega
      unfold Full at h2; push Not at h2
      obtain ⟨d, h3, h4⟩ := h2
      refine ⟨d, fun D hD hne => h3 D (Finset.mem_erase.2 ⟨hne, hD⟩), fun h5 => h4 (hMf d ?_)⟩
      intro D hD
      by_cases hne : D = C.1
      · rw [hne]; exact h5
      · exact h3 D (Finset.mem_erase.2 ⟨hne, hD⟩)
    choose d hd1 hd2 using h1
    let L : (M → ℚ) →ₗ[ℚ] (E → ℚ) :=
      { toFun := fun a e => ∑ C, a C * d C e
        map_add' := fun a b => by funext e; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a => by funext e; simp [Finset.mul_sum, mul_assoc] }
    have hL : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      funext C
      have h1 : ∑ e ∈ C.1, L a e = a C * ∑ e ∈ C.1, d C e := by
        change ∑ e ∈ C.1, ∑ D, a D * d D e = _
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        rw [Finset.sum_eq_single C (fun D _ hne => ?_) (by simp)]
        rw [hd1 D C.1 C.2 (fun h => hne (Subtype.ext h.symm)), mul_zero]
      rw [ha] at h1
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (hd2 C)
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  · simpa using LinearMap.finrank_le_finrank_of_injective (sums_injective hMf)

variable {w : E → ℚ}

theorem pos_of_not_covered (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w) (e : E) :
    0 < w e :=
  lt_of_le_of_ne (hw.nonneg e) fun h => hn (hm.contract w hw ⟨e, h.symm⟩)

/-- For a member `C` without `e`, choices that hit each tight member without `e` once, and that meet
`C` in any given element. -/
theorem exists_choices (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w) {e : E}
    {C : Finset E} (hC : C ∈ tight F w) (he : e ∉ C) :
    ∃ σ : E → S, ∀ f ∈ C, f ∈ B (σ f) ∧ ∀ D ∈ tight F w, e ∉ D → (D ∩ B (σ f)).card = 1 := by
  obtain ⟨t, μ, h0, h1, h2⟩ := hm.delete w e hw
  have h3 : ∀ D ∈ tight F w, e ∉ D → (∀ s, μ s ≠ 0 → (D ∩ B s).card = 1) ∧
      ∀ g ∈ D, ∑ s, μ s * chi (B s) g = w g := fun D hD heD =>
    cover_tight hm.odd hD h0 h1 fun g hg => by
      have := h2 g; rwa [Function.update_of_ne (ne_of_mem_of_not_mem hg heD)] at this
  have h4 : ∀ f ∈ C, ∃ s, μ s ≠ 0 ∧ f ∈ B s := by
    intro f hf
    have h5 := (h3 C hC he).2 f hf
    have h6 : ∑ s, μ s * chi (B s) f ≠ 0 := by rw [h5]; exact (pos_of_not_covered hm hw hn f).ne'
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
    refine ⟨s, left_ne_zero_of_mul hs, ?_⟩
    by_contra h; exact right_ne_zero_of_mul hs (by simp [chi, h])
  have h7 : ∀ f, ∃ s, f ∈ C → μ s ≠ 0 ∧ f ∈ B s := by
    intro f
    by_cases hf : f ∈ C
    · obtain ⟨s, hs⟩ := h4 f hf; exact ⟨s, fun _ => hs⟩
    · have hne : ∑ s, μ s ≠ 0 := by rw [h1]; exact one_ne_zero
      obtain ⟨s, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨s, fun h => absurd h hf⟩
  choose σ hσ using h7
  exact ⟨σ, fun f hf => ⟨(hσ f hf).2, fun D hD heD => (h3 D hD heD).1 _ (hσ f hf).1⟩⟩

theorem chi_choice {σ : E → S} {C : Finset E}
    (h : ∀ f ∈ C, f ∈ B (σ f) ∧ (C ∩ B (σ f)).card = 1) {f g : E} (hf : f ∈ C) (hg : g ∈ C) :
    chi (B (σ f)) g = if g = f then 1 else 0 := by
  obtain ⟨h1, h2⟩ := h f hf
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h2
  have hfa : f = a := by
    have : f ∈ C ∩ B (σ f) := Finset.mem_inter.2 ⟨hf, h1⟩
    rw [ha] at this; exact Finset.mem_singleton.1 this
  unfold chi
  refine if_congr ⟨fun h3 => ?_, fun h3 => h3 ▸ h1⟩ rfl rfl
  have : g ∈ C ∩ B (σ f) := Finset.mem_inter.2 ⟨hg, h3⟩
  rw [ha] at this; rw [Finset.mem_singleton.1 this, hfa]

/-- The combination of the choices and of `e` with given coefficients. -/
def combo (B : S → Finset E) (σ : E → S) (e : E) (C : Finset E) (q : (C → ℚ) × ℚ) (g : E) : ℚ :=
  ∑ f : C, q.1 f * chi (B (σ f)) g + q.2 * if g = e then 1 else 0

/-- Its sums over the members of `M` with `e`, and the total of its coefficients. -/
def comboMap (B : S → Finset E) (σ : E → S) (e : E) (C : Finset E) (M : Finset (Finset E)) :
    ((C → ℚ) × ℚ) →ₗ[ℚ] ((M.filter (e ∈ ·) → ℚ) × ℚ) where
  toFun q := (fun D => ∑ g ∈ D.1, combo B σ e C q g, ∑ f, q.1 f)
  map_add' q q' := by
    refine Prod.ext (funext fun D => ?_) ?_
    · simp only [combo, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    · simp [Finset.sum_add_distrib]
  map_smul' c q := by
    refine Prod.ext (funext fun D => ?_) ?_
    · simp only [combo, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum, mul_add, mul_assoc]
    · simp [Finset.mul_sum]

theorem sum_combo {σ : E → S} {e : E} {C D : Finset E} (q : (C → ℚ) × ℚ)
    (hD : e ∉ D) (h : ∀ f ∈ C, (D ∩ B (σ f)).card = 1) :
    ∑ g ∈ D, combo B σ e C q g = ∑ f, q.1 f := by
  unfold combo
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : ∑ g ∈ D, q.2 * (if g = e then (1 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero fun g hg => by rw [ite_eq_right (ne_of_mem_of_not_mem hg hD), mul_zero]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, sum_chi, h f f.2]; simp

theorem combo_on {σ : E → S} {e : E} {C : Finset E} (q : (C → ℚ) × ℚ) (he : e ∉ C)
    (h : ∀ f ∈ C, f ∈ B (σ f) ∧ (C ∩ B (σ f)).card = 1) (g : C) : combo B σ e C q g = q.1 g := by
  unfold combo
  rw [ite_eq_right (ne_of_mem_of_not_mem g.2 he), mul_zero, add_zero, Finset.sum_eq_single g]
  · rw [chi_choice h g.2 g.2]; simp
  · intro f _ hne
    rw [chi_choice h f.2 g.2, ite_eq_right (fun h => hne (Subtype.ext h.symm)), mul_zero]
  · simp

theorem comboMap_injective {T M : Finset (Finset E)} (hM : Base T M) {σ : E → S} {e : E}
    {C : Finset E} (hC : C ∈ M) (he : e ∉ C)
    (h : ∀ f ∈ C, f ∈ B (σ f) ∧ ∀ D ∈ M, e ∉ D → (D ∩ B (σ f)).card = 1) :
    Function.Injective (comboMap B σ e C M) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h1 : ∀ D ∈ M, e ∈ D → ∑ g ∈ D, combo B σ e C q g = 0 := fun D hD heD =>
    congrFun (congrArg Prod.fst hq) ⟨D, Finset.mem_filter.2 ⟨hD, heD⟩⟩
  have h2 : ∑ f, q.1 f = 0 := congrArg Prod.snd hq
  have h3 : combo B σ e C q = 0 := hM.full _ fun D hD => by
    by_cases heD : e ∈ D
    · exact h1 D hD heD
    · rw [sum_combo q heD fun f hf => (h f hf).2 D hD heD, h2]
  have h4 : q.1 = 0 := funext fun g => by
    rw [← combo_on q he (fun f hf => ⟨(h f hf).1, (h f hf).2 C hC he⟩) g, h3]; rfl
  refine Prod.ext h4 ?_
  have h5 := congrFun h3 e
  simp only [combo, h4, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_true,
    mul_one] at h5
  exact h5

/-- A member without `e` is no larger than the number of members of a base with `e`. -/
theorem card_le_of_notMem (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    {M : Finset (Finset E)} (hM : Base (tight F w) M) {e : E} {C : Finset E} (hC : C ∈ M)
    (he : e ∉ C) : C.card ≤ (M.filter (e ∈ ·)).card := by
  obtain ⟨σ, hσ⟩ := exists_choices hm hw hn (hM.sub hC) he
  have h := LinearMap.finrank_le_finrank_of_injective (comboMap_injective hM hC he
    fun f hf => ⟨(hσ f hf).1, fun D hD => (hσ f hf).2 D (hM.sub hD)⟩)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h
  omega

/-- Counting pairs in two ways turns the inequalities into equalities. -/
theorem count_pairs {M : Finset (Finset E)} (hcard : M.card = Fintype.card E)
    (hne : ∀ C ∈ M, C ≠ univ)
    (hle : ∀ C ∈ M, ∀ e, e ∉ C → C.card ≤ (M.filter (e ∈ ·)).card) :
    (∀ C ∈ M, ∀ e, e ∉ C → C.card = (M.filter (e ∈ ·)).card) ∧ ∀ e, ∃ C ∈ M, e ∉ C := by
  classical
  let n := Fintype.card E
  let c : Finset E → ℚ := fun C => 1 / ((n : ℚ) - C.card)
  let r : E → ℚ := fun e => 1 / ((n : ℚ) - (M.filter (e ∈ ·)).card)
  have hC : ∀ C ∈ M, C.card < n := fun C hC =>
    Finset.card_lt_univ_of_notMem (x := (by
      have := hne C hC
      exact Classical.choose (not_forall.1 fun h => this (Finset.eq_univ_iff_forall.2 h))))
      (Classical.choose_spec (not_forall.1 fun h => hne C hC (Finset.eq_univ_iff_forall.2 h)))
  have hR : ∀ e, ∀ C ∈ M, e ∉ C → (M.filter (e ∈ ·)).card < n := fun e C hC he => by
    rw [show n = M.card from hcard.symm]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => he (Finset.mem_filter.1 (h hC)).2⟩
  have hterm : ∀ C ∈ M, ∀ e, e ∉ C → c C ≤ r e := fun C hCM e he => by
    have h1 : (C.card : ℚ) ≤ (M.filter (e ∈ ·)).card := by exact_mod_cast hle C hCM e he
    have h2 : ((M.filter (e ∈ ·)).card : ℚ) < n := by exact_mod_cast hR e C hCM he
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have s1 : ∑ C ∈ M, ∑ e, (if e ∉ C then c C else 0) = n := by
    have : ∀ C ∈ M, ∑ e, (if e ∉ C then c C else 0) = 1 := fun C hCM => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h1 : (univ.filter fun e => e ∉ C).card = n - C.card := by
        rw [← Finset.card_compl]; congr 1; ext; simp
      rw [h1, Nat.cast_sub (hC C hCM).le]
      have : (C.card : ℚ) < n := by exact_mod_cast hC C hCM
      exact mul_one_div_cancel (by linarith)
    rw [Finset.sum_congr rfl this]; simp [hcard, n]
  have s2 : ∀ e, ∑ C ∈ M, (if e ∉ C then r e else 0) = if ∃ C ∈ M, e ∉ C then 1 else 0 := by
    intro e
    split_ifs with h
    · obtain ⟨C, hCM, he⟩ := h
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h1 := Finset.card_filter_add_card_filter_not (s := M) (e ∈ ·)
      have h2 : ((M.filter (e ∈ ·)).card : ℚ) < n := by exact_mod_cast hR e C hCM he
      have h3 : ((M.filter fun C => e ∉ C).card : ℚ) = n - (M.filter (e ∈ ·)).card := by
        rw [hcard] at h1
        have : ((M.filter (e ∈ ·)).card : ℚ) + (M.filter fun C => e ∉ C).card = n := by
          exact_mod_cast h1
        linarith
      rw [h3]; exact mul_one_div_cancel (by linarith)
    · push Not at h
      exact Finset.sum_eq_zero fun C hCM => by simp [h C hCM]
  have s3 : ∑ e, (if ∃ C ∈ M, e ∉ C then (1 : ℚ) else 0) ≤ n := by
    calc _ ≤ ∑ _e : E, (1 : ℚ) := Finset.sum_le_sum fun e _ => by split_ifs <;> norm_num
      _ = n := by simp [n]
  have s4 : ∑ C ∈ M, ∑ e, (if e ∉ C then c C else 0) ≤ ∑ C ∈ M, ∑ e, (if e ∉ C then r e else 0) :=
    Finset.sum_le_sum fun C hCM => Finset.sum_le_sum fun e _ => by
      split_ifs with h
      · exact le_rfl
      · exact hterm C hCM e h
  have s5 : ∑ C ∈ M, ∑ e, (if e ∉ C then r e else 0)
      = ∑ e, (if ∃ C ∈ M, e ∉ C then (1 : ℚ) else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => s2 e
  constructor
  · intro C hCM e he
    have h1 := (Finset.sum_eq_sum_iff_of_le fun C hCM => Finset.sum_le_sum fun e _ => by
      split_ifs with h
      · exact le_rfl
      · exact hterm C hCM e h).1 (le_antisymm s4 (by rw [s5, s1]; exact s3)) C hCM
    have h2 := (Finset.sum_eq_sum_iff_of_le fun e _ => by
      split_ifs with h
      · exact le_rfl
      · exact hterm C hCM e h).1 h1 e (mem_univ e)
    rw [ite_eq_left he, ite_eq_left he] at h2
    have h3 := inv_of_one_div h2
    have h4 : (C.card : ℚ) = (M.filter (e ∈ ·)).card := by linarith
    exact_mod_cast h4
  · by_contra hc
    push Not at hc
    obtain ⟨e, he⟩ := hc
    have : ∑ e, (if ∃ C ∈ M, e ∉ C then (1 : ℚ) else 0) < n := by
      calc _ < ∑ _e : E, (1 : ℚ) := Finset.sum_lt_sum (fun e _ => by split_ifs <;> norm_num)
            ⟨e, mem_univ e, by rw [ite_eq_right (by push Not; exact he)]; norm_num⟩
        _ = n := by simp [n]
    rw [← s5] at this; linarith

/-- **All tight members have one size `r`, each element lies in `r` of a base, and all lengths are
`1 / r`.** -/
theorem base_regular [Nonempty S] (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    {M : Finset (Finset E)} (hM : Base (tight F w) M) :
    ∃ r : ℕ, 0 < r ∧ (∀ e, w e = 1 / r) ∧ (∀ e, (M.filter (e ∈ ·)).card = r) ∧
      (∀ e, ∃ C ∈ M, e ∉ C) ∧ ∀ C ∈ tight F w, C.card = r := by
  have hsh := hm.shape M (hM.sub.trans (Finset.filter_subset _ _)) hM.full
  obtain ⟨h1, h2⟩ := count_pairs hM.card hsh.1
    fun C hC e he => card_le_of_notMem hm hw hn hM hC he
  obtain ⟨e₀⟩ : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨s⟩ := ‹Nonempty S›
    classical
    exact hn ⟨fun t => if t = s then 1 else 0, fun t => by dsimp only; split_ifs <;> norm_num, by simp,
      fun e => h.elim e⟩
  obtain ⟨C₀, hC₀, he₀⟩ := h2 e₀
  have h3 : ∀ C ∈ M, C.card = C₀.card := by
    intro C hC
    by_cases hu : C ∪ C₀ = univ
    · exact hsh.2 C hC C₀ hC₀ hu
    · obtain ⟨e, he⟩ := not_forall.1 fun h => hu (Finset.eq_univ_iff_forall.2 h)
      rw [Finset.mem_union, not_or] at he
      rw [h1 C hC e he.1, h1 C₀ hC₀ e he.2]
  have h4 : 0 < C₀.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro h
    have := (mem_tight.1 (hM.sub hC₀)).2
    rw [h] at this; simp at this
  have h5 : (C₀.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h4.ne'
  have h6 : ∀ e, w e = 1 / C₀.card := by
    have : (fun e => w e - 1 / C₀.card) = 0 := hM.full _ fun C hC => by
      rw [Finset.sum_sub_distrib, (mem_tight.1 (hM.sub hC)).2, Finset.sum_const, h3 C hC,
        nsmul_eq_mul, mul_one_div_cancel h5, sub_self]
    intro e
    have := congrFun this e
    simp only [Pi.zero_apply] at this; linarith
  refine ⟨C₀.card, h4, h6, fun e => ?_, h2, fun C hC => ?_⟩
  · obtain ⟨C, hC, he⟩ := h2 e
    rw [← h1 C hC e he, h3 C hC]
  · have h7 := (mem_tight.1 hC).2
    simp only [h6, Finset.sum_const, nsmul_eq_mul] at h7
    have h8 : (C.card : ℚ) = C₀.card := by
      rw [mul_one_div, div_eq_one_iff_eq h5] at h7; exact h7
    exact_mod_cast h8

/-- There are no tight members outside a base. -/
theorem base_eq_tight [Nonempty S] (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    {M : Finset (Finset E)} (hM : Base (tight F w) M) :
    M = tight F w := by
  refine Finset.Subset.antisymm hM.sub fun C hC => ?_
  by_contra hCM
  obtain ⟨r, hr, hwr, hcol, _, hcards⟩ := base_regular hm hw hn hM
  -- some member can be exchanged for `C`
  choose N hN1 hN2 using fun D : M => hM.dual D.2
  obtain ⟨D, hD⟩ : ∃ D : M, ∑ e ∈ C, N D e ≠ 0 := by
    by_contra hc
    push Not at hc
    have hspan : ∀ y : E → ℚ, ∑ e ∈ C, y e = 0 := by
      intro y
      have hy : (fun e => y e - ∑ D : M, (∑ g ∈ D.1, y g) * N D e) = 0 := hM.full _ fun A hA => by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp only [← Finset.mul_sum]
        rw [Finset.sum_eq_single (⟨A, hA⟩ : M) (fun D _ hne => ?_) (by simp), hN1 ⟨A, hA⟩, mul_one, sub_self]
        rw [hN2 D A hA (fun h => hne (Subtype.ext h.symm)), mul_zero]
      have hy' : ∀ e, y e = ∑ D : M, (∑ g ∈ D.1, y g) * N D e := fun e => by
        have := congrFun hy e; simp only [Pi.zero_apply] at this; linarith
      rw [Finset.sum_congr rfl fun e _ => hy' e, Finset.sum_comm]
      exact Finset.sum_eq_zero fun D _ => by rw [← Finset.mul_sum, hc D, mul_zero]
    have := hspan w
    rw [(mem_tight.1 hC).2] at this
    exact one_ne_zero this
  have hCe : C ∉ M.erase D.1 := fun h => hCM (Finset.mem_of_mem_erase h)
  have hM' : Base (tight F w) (insert C (M.erase D.1)) := by
    refine ⟨Finset.insert_subset hC ((Finset.erase_subset _ _).trans hM.sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hCe, Finset.card_erase_of_mem D.2, ← hM.card]
      have := Finset.card_pos.2 ⟨D.1, D.2⟩
      omega
    · intro d hd
      have h1 : (fun e => d e - (∑ g ∈ D.1, d g) * N D e) = 0 := hM.full _ fun A hA => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        by_cases hAD : A = D.1
        · rw [hAD, hN1, mul_one, sub_self]
        · rw [hN2 D A hA hAD, mul_zero, sub_zero]
          exact hd A (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hAD, hA⟩))
      have h2 : ∀ e, d e = (∑ g ∈ D.1, d g) * N D e := fun e => by
        have := congrFun h1 e; simp only [Pi.zero_apply] at this; linarith
      have h3 := hd C (Finset.mem_insert_self _ _)
      rw [Finset.sum_congr rfl fun e _ => h2 e, ← Finset.mul_sum] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_right hD
      funext e; rw [h2 e, h4, zero_mul]; rfl
  obtain ⟨r', hr', hwr', hcol', _, _⟩ := base_regular hm hw hn hM'
  have hCD : C = D.1 := by
    ext e
    have hrr : r = r' := by
      have h1 := (hwr e).symm.trans (hwr' e)
      have := inv_of_one_div h1
      exact_mod_cast this
    have h1 := hcol e
    have h2 := hcol' e
    have hDe : D.1 ∉ M.erase D.1 := Finset.notMem_erase _ _
    rw [← Finset.insert_erase D.2, Finset.filter_insert] at h1
    rw [Finset.filter_insert] at h2
    have h3 : D.1 ∉ (M.erase D.1).filter (e ∈ ·) := fun h => hDe (Finset.mem_filter.1 h).1
    have h4 : C ∉ (M.erase D.1).filter (e ∈ ·) := fun h => hCe (Finset.mem_filter.1 h).1
    by_cases a : e ∈ C <;> by_cases b : e ∈ D.1 <;> simp only [a, b, iff_true, iff_false, ite_true,
      ite_false, not_true] at h1 h2 ⊢
    · rw [Finset.card_insert_of_notMem h4] at h2; omega
    · rw [Finset.card_insert_of_notMem h3] at h1; omega
  exact hCM (hCD ▸ D.2)

end Regular

/-! ## 3. Three assignments and three members that cross -/

section Core

variable {E S : Type} [Fintype E] [DecidableEq E] [Fintype S] [Nonempty S]
variable {F : Finset (Finset E)} {B : S → Finset E} {w : E → ℚ}

/-- A vector with sum zero on all tight members without `e`, and zero on one of them, is zero away
from `e`. -/
theorem rigid (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    (hT : Base (tight F w) (tight F w)) {e : E} {C : Finset E} (hC : C ∈ tight F w) (he : e ∉ C)
    {y : E → ℚ} (h1 : ∀ D ∈ tight F w, e ∉ D → ∑ g ∈ D, y g = 0) (h2 : ∀ g ∈ C, y g = 0) :
    ∀ g, g ≠ e → y g = 0 := by
  obtain ⟨r, _, _, hcol, _, hcards⟩ := base_regular hm hw hn hT
  obtain ⟨σ, hσ⟩ := exists_choices hm hw hn hC he
  have hinj := comboMap_injective hT hC he hσ
  have hsurj : Function.Surjective (comboMap B σ e C (tight F w)) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hcol e, hcards C hC]
  obtain ⟨q, hq⟩ := hsurj (fun D => ∑ g ∈ D.1, y g, 0)
  have h3 : ∑ f, q.1 f = 0 := congrArg Prod.snd hq
  have h4 : (fun g => combo B σ e C q g - y g) = 0 := hT.full _ fun D hD => by
    rw [Finset.sum_sub_distrib]
    by_cases heD : e ∈ D
    · rw [sub_eq_zero]
      exact congrFun (congrArg Prod.fst hq) ⟨D, Finset.mem_filter.2 ⟨hD, heD⟩⟩
    · rw [sum_combo q heD fun f hf => (hσ f hf).2 D hD heD, h3, h1 D hD heD, sub_zero]
  have h5 : ∀ g, y g = combo B σ e C q g := fun g => by
    have := congrFun h4 g; simp only [Pi.zero_apply] at this; linarith
  have h6 : ∀ g : C, q.1 g = 0 := fun g => by
    rw [← combo_on q he (fun f hf => ⟨(hσ f hf).1, (hσ f hf).2 C hC he⟩) g, ← h5]; exact h2 g g.2
  intro g hg
  rw [h5, combo, Finset.sum_eq_zero fun f _ => by rw [h6 f, zero_mul], ite_eq_right hg]; ring

theorem odd_sum_mod {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ a ∈ s, Odd (f a)) :
    (∑ a ∈ s, f a) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have h2 := Nat.odd_iff.1 (h a (Finset.mem_insert_self _ _))
    omega

/-- **The choices around one element `e`.** They are indexed by a tight member `C` without `e`,
every other element lies in exactly one of them, and `e` lies in at least three. Any choice that
hits each tight member without `e` once is one of them. -/
theorem choices_partition (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    (hT : Base (tight F w) (tight F w)) {e : E} {C : Finset E} (hC : C ∈ tight F w) (he : e ∉ C) :
    ∃ σ : E → S, (∀ f ∈ C, f ∈ B (σ f) ∧ ∀ D ∈ tight F w, e ∉ D → (D ∩ B (σ f)).card = 1) ∧
      (∀ s, (∀ D ∈ tight F w, e ∉ D → (D ∩ B s).card = 1) → ∃ f ∈ C, B s = B (σ f)) ∧
      (∀ g, g ≠ e → (C.filter fun f => g ∈ B (σ f)).card = 1) ∧
      3 ≤ (C.filter fun f => e ∈ B (σ f)).card := by
  obtain ⟨r, hr, hwr, hcol, _, hcards⟩ := base_regular hm hw hn hT
  obtain ⟨σ, hσ⟩ := exists_choices hm hw hn hC he
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hch : ∀ f ∈ C, f ∈ B (σ f) ∧ (C ∩ B (σ f)).card = 1 := fun f hf =>
    ⟨(hσ f hf).1, (hσ f hf).2 C hC he⟩
  obtain ⟨D₀, hD₀, heD₀⟩ : ∃ D ∈ tight F w, e ∈ D := by
    obtain ⟨D, hD⟩ := Finset.card_pos.1 (by rw [hcol e]; exact hr)
    exact ⟨D, (Finset.mem_filter.1 hD).1, (Finset.mem_filter.1 hD).2⟩
  have hone : ∀ g, g ≠ e → (C.filter fun f => g ∈ B (σ f)).card = 1 := by
    have h1 := rigid hm hw hn hT hC he (y := fun g => 1 - ∑ f ∈ C, chi (B (σ f)) g)
      (fun D hD heD => by
        have h0 : ∀ f ∈ C, ∑ g ∈ D, chi (B (σ f)) g = 1 := fun f hf => by
          rw [sum_chi, (hσ f hf).2 D hD heD, Nat.cast_one]
        rw [Finset.sum_sub_distrib, Finset.sum_comm (s := D) (t := C), Finset.sum_congr rfl h0]
        simp [hcards D hD, hcards C hC])
      (fun g hg => by
        rw [Finset.sum_congr rfl fun f hf => chi_choice hch hf hg]; simp [hg])
    intro g hg
    have h2 := h1 g hg
    have h3 : ∑ f ∈ C, chi (B (σ f)) g = ((C.filter fun f => g ∈ B (σ f)).card : ℚ) := by
      simp [chi]
    rw [h3] at h2
    have h4 : ((C.filter fun f => g ∈ B (σ f)).card : ℚ) = 1 := by linarith
    exact_mod_cast h4
  refine ⟨σ, hσ, fun s hs => ?_, hone, ?_⟩
  · obtain ⟨f, hf⟩ := Finset.card_eq_one.1 (hs C hC he)
    have hfm : f ∈ C ∩ B s := by rw [hf]; exact Finset.mem_singleton_self f
    obtain ⟨hfC, hfs⟩ := Finset.mem_inter.1 hfm
    refine ⟨f, hfC, ?_⟩
    have h1 := rigid hm hw hn hT hC he (y := fun g => chi (B s) g - chi (B (σ f)) g)
      (fun D hD heD => by
        rw [Finset.sum_sub_distrib, sum_chi, sum_chi, hs D hD heD, (hσ f hfC).2 D hD heD, sub_self])
      (fun g hg => by
        rw [chi_choice hch hfC hg, sub_eq_zero]
        unfold chi
        refine if_congr ⟨fun h => ?_, fun h => h ▸ hfs⟩ rfl rfl
        have : g ∈ C ∩ B s := Finset.mem_inter.2 ⟨hg, h⟩
        rw [hf] at this; exact Finset.mem_singleton.1 this)
    have h2 : ∀ g, g ≠ e → (g ∈ B s ↔ g ∈ B (σ f)) := fun g hg => by
      have := h1 g hg
      unfold chi at this
      by_cases a : g ∈ B s <;> by_cases b : g ∈ B (σ f) <;> simp [a, b] at this ⊢
    have hp1 := Nat.odd_iff.1 (hm.odd D₀ (mem_tight.1 hD₀).1 s)
    have hp2 := Nat.odd_iff.1 (hm.odd D₀ (mem_tight.1 hD₀).1 (σ f))
    have h3 : (D₀.erase e) ∩ B s = (D₀.erase e) ∩ B (σ f) := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1, (h2 g h.1.1).1 h.2⟩, fun h => ⟨h.1, (h2 g h.1.1).2 h.2⟩⟩
    have h4 : ∀ s, (D₀ ∩ B s).card = ((D₀.erase e) ∩ B s).card + if e ∈ B s then 1 else 0 := by
      intro s
      conv_lhs => rw [← Finset.insert_erase heD₀]
      split_ifs with h
      · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem]
        exact fun h => Finset.notMem_erase e D₀ (Finset.mem_inter.1 h).1
      · rw [Finset.insert_inter_of_notMem h, add_zero]
    rw [h4] at hp1 hp2
    rw [h3] at hp1
    ext g
    by_cases hg : g = e
    · subst hg
      by_cases a : g ∈ B s <;> by_cases b : g ∈ B (σ f) <;> simp only [a, b, ite_true, ite_false] at hp1 hp2 ⊢ <;> omega
    · exact h2 g hg
  · have h2 : 2 ≤ (C.filter fun f => e ∈ B (σ f)).card := by
      by_contra hlt
      classical
      refine hn ⟨fun s => ∑ f ∈ C, if σ f = s then 1 / (r : ℚ) else 0, fun s =>
        Finset.sum_nonneg fun f _ => by split_ifs <;> positivity, ?_, fun g => ?_⟩
      · rw [Finset.sum_comm]
        simp [hcards C hC, hr0]
      · have h3 : ∑ s, (∑ f ∈ C, if σ f = s then 1 / (r : ℚ) else 0) * chi (B s) g
            = (C.filter fun f => g ∈ B (σ f)).card * (1 / r) := by
          simp only [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← Finset.mul_sum, mul_comm]
          congr 1
          simp [chi]
        rw [h3, hwr g]
        have h4 : (C.filter fun f => g ∈ B (σ f)).card ≤ 1 := by
          by_cases hg : g = e
          · subst hg; omega
          · exact (hone g hg).le
        have h5 : ((C.filter fun f => g ∈ B (σ f)).card : ℚ) ≤ 1 := by exact_mod_cast h4
        exact mul_le_of_le_one_left (by positivity) h5
    have h3 := odd_sum_mod C (fun f => (D₀ ∩ B (σ f)).card)
      fun f _ => hm.odd D₀ (mem_tight.1 hD₀).1 _
    have h4 : ∑ f ∈ C, (D₀ ∩ B (σ f)).card = ∑ g ∈ D₀, (C.filter fun f => g ∈ B (σ f)).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := D₀)
        (fun f g => g ∈ B (σ f))
      simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_mem_eq_inter] using this
    rw [h4, ← Finset.add_sum_erase _ _ heD₀, Finset.sum_congr rfl fun g hg =>
      hone g (Finset.ne_of_mem_erase hg), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem heD₀, hcards D₀ hD₀, hcards C hC] at h3
    omega

/-- **Each tight member has its own choice**, which hits it more than once and all the others
once. -/
theorem exists_partner (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w)
    (hT : Base (tight F w) (tight F w)) {C₀ : Finset E} (h2 : 2 ≤ C₀.card)
    (hC₀ : C₀ ∈ tight F w) {C : Finset E}
    (hC : C ∈ tight F w) :
    ∃ s, (∀ D ∈ tight F w, D ≠ C → (D ∩ B s).card = 1) ∧ (C ∩ B s).card ≠ 1 := by
  obtain ⟨r, hr, hwr, hcol, hout, hcards⟩ := base_regular hm hw hn hT
  have hr2 : 2 ≤ r := by rw [← hcards C₀ hC₀]; exact h2
  have hr0 : (0 : ℚ) < r := Nat.cast_pos.2 hr
  obtain ⟨N, hN1, hN2⟩ := hT.dual hC
  have hother : ∀ e, ∃ D ∈ tight F w, D ≠ C ∧ e ∈ D := by
    intro e
    obtain ⟨D, hD, hne⟩ := Finset.exists_mem_ne (s := (tight F w).filter (e ∈ ·))
      (by rw [hcol e]; omega) C
    exact ⟨D, (Finset.mem_filter.1 hD).1, hne, (Finset.mem_filter.1 hD).2⟩
  have hneg : ∃ e, N e < 0 := by
    by_contra hc
    push Not at hc
    have : ∀ e, N e = 0 := fun e => by
      obtain ⟨D, hD, hne, heD⟩ := hother e
      exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ => hc g).1 (hN2 D hD hne) e heD
    rw [Finset.sum_eq_zero fun e _ => this e] at hN1
    exact zero_ne_one hN1
  obtain ⟨θ, hθ, hz, hend⟩ := ray hw (pos_of_not_covered hm hw hn) (fun D hD => by
    by_cases h : D = C
    · rw [h, hN1]; norm_num
    · rw [hN2 D hD h]) hneg
  have hzD : ∀ D ∈ tight F w, D ≠ C → D ∈ tight F fun e => w e + θ * N e := fun D hD hne => by
    obtain ⟨g1, g2⟩ := mem_tight.1 hD
    refine mem_tight.2 ⟨g1, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hN2 D hD hne, g2, mul_zero, add_zero]
  have hcov : Covered B fun e => w e + θ * N e := by
    rcases hend with h | ⟨A, hA, hA1, hA2⟩
    · exact hm.contract _ hz h
    · by_contra hzn
      have hfull : Full (tight F fun e => w e + θ * N e) := fun d hd => by
        have h3 : (fun e => d e - (∑ g ∈ C, d g) * N e) = 0 := hT.full _ fun D hD => by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          by_cases h : D = C
          · rw [h, hN1, mul_one, sub_self]
          · rw [hN2 D hD h, mul_zero, sub_zero]; exact hd D (hzD D hD h)
        have h4 : ∀ e, d e = (∑ g ∈ C, d g) * N e := fun e => by
          have := congrFun h3 e; simp only [Pi.zero_apply] at this; linarith
        have h5 := hd A (mem_tight.2 ⟨hA, hA2⟩)
        rw [Finset.sum_congr rfl fun e _ => h4 e, ← Finset.mul_sum] at h5
        have h6 := (mul_eq_zero.1 h5).resolve_right hA1.ne
        funext e; rw [h4 e, h6, zero_mul]; rfl
      obtain ⟨M, hM⟩ := exists_base hfull
      obtain ⟨r', _, hwr', _, _, hcards'⟩ := base_regular hm hz hzn hM
      obtain ⟨e, he⟩ := hneg
      obtain ⟨D, hD, hne, _⟩ := hother e
      have h3 : r' = r := by rw [← hcards' D (hzD D hD hne), hcards D hD]
      have h4 := hwr' e
      rw [h3, ← hwr e] at h4
      have h5 : θ * N e < 0 := mul_neg_of_pos_of_neg hθ he
      linarith
  obtain ⟨μ, h0, h1, h3⟩ := hcov
  have hne : ∑ s, μ s ≠ 0 := by rw [h1]; exact one_ne_zero
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h4 : ∀ D ∈ tight F w, D ≠ C → (D ∩ B s).card = 1 := fun D hD hne =>
    (cover_tight hm.odd (hzD D hD hne) h0 h1 fun g _ => h3 g).1 s hs
  refine ⟨s, h4, fun h5 => ?_⟩
  have h6 : (fun g => chi (B s) g - w g) = 0 := hT.full _ fun D hD => by
    rw [Finset.sum_sub_distrib, sum_chi, (mem_tight.1 hD).2]
    by_cases h : D = C
    · rw [h, h5]; simp
    · rw [h4 D hD h]; simp
  obtain ⟨e, _⟩ := hneg
  have h7 := congrFun h6 e
  simp only [Pi.zero_apply, hwr e, chi] at h7
  have h8 : (1 : ℚ) / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2)
  have h9 : (0 : ℚ) < 1 / r := by positivity
  split_ifs at h7 <;> linarith

/-- What a smallest system without a cover contains. -/
structure Triple (F : Finset (Finset E)) (B : S → Finset E) (r : ℕ) (e : E) (s : Fin 3 → S)
    (C : Fin 3 → Finset E) : Prop where
  short : ∀ D ∈ F, r ≤ D.card
  mem : ∀ i, C i ∈ F
  card : ∀ i, (C i).card = r
  left : ∀ i, e ∈ B (s i)
  right : ∀ i, e ∈ C i
  meet : ∀ i j, i ≠ j → ∀ g, g ∈ B (s i) → g ∈ B (s j) → g = e
  own : ∀ i, (C i ∩ B (s i)).card ≠ 1
  single : ∀ D ∈ F, D.card = r → ∀ i j, i ≠ j → (D ∩ B (s i)).card = 1 ∨ (D ∩ B (s j)).card = 1
  swap : ∀ i j, i ≠ j → ∀ t t', (∀ g, chi (B t) g + chi (B t') g = chi (B (s i)) g + chi (B (s j)) g) →
    B t = B (s i) ∨ B t = B (s j)

/-- **The core of a smallest system without a cover.** -/
theorem exists_triple (hm : Minimal F B) (hw : Feasible F w) (hn : ¬ Covered B w) :
    ∃ r e s C, Triple F B r e s C := by
  classical
  obtain ⟨w, hw, hn, hfull⟩ := exists_vertex hm hw hn
  obtain ⟨M, hM⟩ := exists_base hfull
  have hT : Base (tight F w) (tight F w) := by
    have := base_eq_tight hm hw hn hM; rwa [this] at hM
  obtain ⟨r, hr, hwr, hcol, hout, hcards⟩ := base_regular hm hw hn hT
  obtain ⟨e⟩ : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨s⟩ := ‹Nonempty S›
    exact hn ⟨fun t => if t = s then 1 else 0, fun t => by dsimp only; split_ifs <;> norm_num,
      by simp, fun e => h.elim e⟩
  obtain ⟨C₀, hC₀, he⟩ := hout e
  obtain ⟨σ, hσ, hclass, hone, hthree⟩ := choices_partition hm hw hn hT hC₀ he
  have hr3 : 3 ≤ C₀.card := hthree.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hr0 : (0 : ℚ) < r := Nat.cast_pos.2 hr
  choose p hp1 hp2 using fun D : tight F w => exists_partner hm hw hn hT (by omega) hC₀ D.2
  -- the partners of the tight members with `e` are the choices `σ f`
  have hφ : ∀ D : (tight F w).filter (e ∈ ·), ∃ f : C₀,
      B (p ⟨D.1, (Finset.mem_filter.1 D.2).1⟩) = B (σ f) := fun D => by
    obtain ⟨f, hf, h⟩ := hclass (p ⟨D.1, (Finset.mem_filter.1 D.2).1⟩) fun A hA heA =>
      hp1 _ A hA fun h => heA (h ▸ (Finset.mem_filter.1 D.2).2)
    exact ⟨⟨f, hf⟩, h⟩
  choose φ hφ using hφ
  have hinj : Function.Injective φ := by
    intro D D' h
    by_contra hne
    have h1 := hp2 ⟨D.1, (Finset.mem_filter.1 D.2).1⟩
    have h2 := hp1 ⟨D'.1, (Finset.mem_filter.1 D'.2).1⟩ D.1 (Finset.mem_filter.1 D.2).1
      fun h => hne (Subtype.ext h)
    rw [hφ D, h, ← hφ D'] at h1
    exact h1 h2
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, by
      rw [Fintype.card_coe, Fintype.card_coe, hcol e, hcards C₀ hC₀]⟩).2
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hthree
  let f : Fin 3 → E := fun i => (t.equivFinOfCardEq htc).symm i
  have hft : ∀ i, f i ∈ C₀ ∧ e ∈ B (σ (f i)) := fun i =>
    Finset.mem_filter.1 (ht ((t.equivFinOfCardEq htc).symm i).2)
  have hfi : Function.Injective f := fun i j h =>
    (t.equivFinOfCardEq htc).symm.injective (Subtype.ext h)
  choose D hD using fun i => hsurj ⟨f i, (hft i).1⟩
  have hDm : ∀ i, (D i).1 ∈ tight F w := fun i => (Finset.mem_filter.1 (D i).2).1
  have hB : ∀ i, B (p ⟨(D i).1, hDm i⟩) = B (σ (f i)) := fun i => by rw [hφ (D i), hD i]
  have huniq : ∀ g, g ≠ e → ∀ a ∈ C₀, ∀ b ∈ C₀, g ∈ B (σ a) → g ∈ B (σ b) → a = b := by
    intro g hg a ha b hb h1 h2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (hone g hg)
    have h3 : a ∈ C₀.filter fun f => g ∈ B (σ f) := Finset.mem_filter.2 ⟨ha, h1⟩
    have h4 : b ∈ C₀.filter fun f => g ∈ B (σ f) := Finset.mem_filter.2 ⟨hb, h2⟩
    rw [hc, Finset.mem_singleton] at h3 h4
    rw [h3, h4]
  have hshort : ∀ A ∈ F, r ≤ A.card := fun A hA => by
    have h1 := hw.long A hA
    simp only [hwr, Finset.sum_const, nsmul_eq_mul] at h1
    rw [mul_one_div, le_div_iff₀ hr0, one_mul] at h1
    exact_mod_cast h1
  refine ⟨r, e, fun i => σ (f i), fun i => (D i).1, hshort, fun i => (mem_tight.1 (hDm i)).1,
    fun i => hcards _ (hDm i), fun i => (hft i).2, fun i => (Finset.mem_filter.1 (D i).2).2,
    fun i j hij g h1 h2 => ?_, fun i => ?_, fun A hA hAr i j hij => ?_, fun i j hij a b hab => ?_⟩
  · by_contra hg
    exact hij (hfi (huniq g hg _ (hft i).1 _ (hft j).1 h1 h2))
  · rw [← hB i]; exact hp2 _
  · have hAt : A ∈ tight F w := by
      refine mem_tight.2 ⟨hA, ?_⟩
      simp only [hwr, Finset.sum_const, nsmul_eq_mul, hAr]
      exact mul_one_div_cancel hr0.ne'
    by_cases h : A = (D i).1
    · right
      rw [← hB j]
      refine hp1 _ A hAt fun h' => hij ?_
      have h1 : D i = D j := Subtype.ext (h.symm.trans h')
      have h2 := (hD i).symm.trans ((congrArg φ h1).trans (hD j))
      have h3 : f i = f j := congrArg (fun z : C₀ => z.1) h2
      exact hfi h3
    · left; rw [← hB i]; exact hp1 _ A hAt h
  · have h1 : ∀ A ∈ tight F w, e ∉ A → (A ∩ B a).card = 1 := fun A hA heA => by
      have h2 : ∑ g ∈ A, (chi (B a) g + chi (B b) g)
          = ∑ g ∈ A, (chi (B (σ (f i))) g + chi (B (σ (f j))) g) :=
        Finset.sum_congr rfl fun g _ => hab g
      simp only [Finset.sum_add_distrib, sum_chi, (hσ _ (hft i).1).2 A hA heA,
        (hσ _ (hft j).1).2 A hA heA] at h2
      have h3 : (A ∩ B a).card + (A ∩ B b).card = 1 + 1 := by exact_mod_cast h2
      have h4 := (hm.odd A (mem_tight.1 hA).1 a).pos
      have h5 := (hm.odd A (mem_tight.1 hA).1 b).pos
      omega
    obtain ⟨c, hc, hac⟩ := hclass a h1
    have h2 := hab c
    have h3 : chi (B a) c = 1 := by unfold chi; rw [hac, ite_eq_left (hσ c hc).1]
    have h4 := chi_nonneg (B b) c
    have hce : c ≠ e := fun h => he (h ▸ hc)
    by_cases h5 : c ∈ B (σ (f i))
    · left; rw [hac, huniq c hce c hc _ (hft i).1 (hσ c hc).1 h5]
    · by_cases h6 : c ∈ B (σ (f j))
      · right; rw [hac, huniq c hce c hc _ (hft j).1 (hσ c hc).1 h6]
      · have h7 : chi (B (σ (f i))) c = 0 := by simp [chi, h5]
        have h8 : chi (B (σ (f j))) c = 0 := by simp [chi, h6]
        rw [h3, h7, h8] at h2; linarith

end Core

/-! ## 4. Connected sets and five parts -/

section Parts

variable {V : Type} {G : SimpleGraph V}

/-- A walk from `a` to `b` whose later vertices all lie in `S`. -/
def Joined (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ReflTransGen (fun x y => G.Adj x y ∧ y ∈ S) a b

theorem Joined.mono {S T : Set V} (h : S ⊆ T) {a b : V} (hj : Joined G S a b) : Joined G T a b :=
  Relation.ReflTransGen.mono (fun _ _ h' => ⟨h'.1, h h'.2⟩) _ _ hj

theorem Joined.symm {S : Set V} {a b : V} (ha : a ∈ S) (hj : Joined G S a b) :
    Joined G S b a ∧ b ∈ S := by
  induction hj with
  | refl => exact ⟨.refl, ha⟩
  | tail _ h ih => exact ⟨ReflTransGen.head ⟨h.1.symm, ih.2⟩ ih.1, h.2⟩

/-- A walk that leaves `T` does so along an edge. -/
theorem Joined.leaves {S T : Set V} {a b : V} (hj : Joined G S a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ G.Adj x y := by
  induction hj with
  | refl => exact absurd ha hb
  | @tail x y _ h ih =>
    by_cases hx : x ∈ T
    · exact ⟨x, hx, y, h.2, hb, h.1⟩
    · exact ih hx

/-- `S` is not empty and any two of its vertices are joined inside it. -/
def Whole (G : SimpleGraph V) (S : Set V) : Prop := ∃ c ∈ S, ∀ x ∈ S, Joined G S c x

theorem Whole.joined {S : Set V} (h : Whole G S) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    Joined G S a b := by
  obtain ⟨c, hc, h⟩ := h
  exact ((h a ha).symm hc).1.trans (h b hb)

theorem Whole.connected {S : Set V} (h : Whole G S) : (G.induce S).Connected := by
  obtain ⟨c, hc, h⟩ := h
  have : Nonempty S := ⟨⟨c, hc⟩⟩
  have key : ∀ x, Joined G S c x → ∀ hx : x ∈ S, (G.induce S).Reachable ⟨c, hc⟩ ⟨x, hx⟩ := by
    intro x hj
    induction hj with
    | refl => exact fun _ => .refl _
    | @tail x y h1 h2 ih =>
      intro hy
      have hx := (Joined.symm hc h1).2
      have h3 : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := h2.1
      exact (ih hx).trans h3.reachable
  exact ⟨fun x y => (key x (h x x.2) x.2).symm.trans (key y (h y y.2) y.2)⟩

theorem whole_single (v : V) : Whole G {v} :=
  ⟨v, rfl, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact .refl⟩

theorem Whole.union_of_mem {S T : Set V} (hS : Whole G S) (hT : Whole G T) {a : V} (ha : a ∈ S)
    (hb : a ∈ T) : Whole G (S ∪ T) :=
  ⟨a, Or.inl ha, fun _ hx => hx.elim (fun h => (hS.joined ha h).mono Set.subset_union_left)
    fun h => (hT.joined hb h).mono Set.subset_union_right⟩

theorem Whole.union {S T : Set V} (hS : Whole G S) (hT : Whole G T) {a b : V} (ha : a ∈ S)
    (hb : b ∈ T) (hab : G.Adj a b) : Whole G (S ∪ T) :=
  ⟨a, Or.inl ha, fun _ hx => hx.elim (fun h => (hS.joined ha h).mono Set.subset_union_left)
    fun h => ReflTransGen.head ⟨hab, Or.inr hb⟩ ((hT.joined hb h).mono Set.subset_union_right)⟩

/-- All vertices joined to `a` inside `S`. -/
def part (G : SimpleGraph V) (S : Set V) (a : V) : Set V := {x | Joined G S a x}

theorem part_subset {S : Set V} {a : V} (ha : a ∈ S) : part G S a ⊆ S :=
  fun _ hx => (Joined.symm ha hx).2

theorem mem_part (S : Set V) (a : V) : a ∈ part G S a := ReflTransGen.refl

theorem part_closed {S : Set V} {a x y : V} (hx : x ∈ part G S a) (hy : y ∈ S) (h : G.Adj x y) :
    y ∈ part G S a := ReflTransGen.tail hx ⟨h, hy⟩

theorem whole_part (S : Set V) (a : V) : Whole G (part G S a) := by
  refine ⟨a, mem_part S a, fun x hx => ?_⟩
  change Joined G S a x at hx
  induction hx with
  | refl => exact .refl
  | tail h1 h2 ih => exact ReflTransGen.tail ih ⟨h2.1, ReflTransGen.tail h1 h2⟩

theorem subset_part {S T : Set V} {a : V} (hT : Whole G T) (ha : a ∈ T) (h : T ⊆ S) :
    T ⊆ part G S a := fun _ hx => (hT.joined ha hx).mono h

/-- In a smallest connected set around `M₁` and `M₂` every other vertex separates them. -/
theorem cut_at {M₁ M₂ Z : Set V} (h1 : Whole G M₁) (h2 : Whole G M₂) (hZ : Whole G Z)
    (z1 : M₁ ⊆ Z) (z2 : M₂ ⊆ Z)
    (hmin : ∀ Z', Whole G Z' → M₁ ⊆ Z' → M₂ ⊆ Z' → Z' ⊆ Z → Z' = Z) {y : V} (hy : y ∈ Z)
    (y1 : y ∉ M₁) (y2 : y ∉ M₂) :
    ∃ D₁ D₂ : Set V, Whole G D₁ ∧ Whole G D₂ ∧ M₁ ⊆ D₁ ∧ M₂ ⊆ D₂ ∧ Disjoint D₁ D₂ ∧
      y ∉ D₁ ∧ y ∉ D₂ ∧ D₁ ∪ (D₂ ∪ {y}) = Z ∧ (∃ x ∈ D₁, G.Adj x y) ∧ ∃ x ∈ D₂, G.Adj x y := by
  obtain ⟨m1, hm1, _⟩ := id h1
  obtain ⟨m2, hm2, _⟩ := id h2
  have s1 : M₁ ⊆ Z \ {y} := fun x hx => ⟨z1 hx, fun h => y1 (h ▸ hx)⟩
  have s2 : M₂ ⊆ Z \ {y} := fun x hx => ⟨z2 hx, fun h => y2 (h ▸ hx)⟩
  have p1 := part_subset (G := G) (s1 hm1)
  have p2 := part_subset (G := G) (s2 hm2)
  have q1 := subset_part h1 hm1 s1
  have q2 := subset_part h2 hm2 s2
  have n1 : y ∉ part G (Z \ {y}) m1 := fun h => (p1 h).2 rfl
  have n2 : y ∉ part G (Z \ {y}) m2 := fun h => (p2 h).2 rfl
  have hdis : Disjoint (part G (Z \ {y}) m1) (part G (Z \ {y}) m2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h3 : m2 ∈ part G (Z \ {y}) m1 :=
      ReflTransGen.trans hx1 (Joined.symm (s2 hm2) hx2).1
    have h4 : M₂ ⊆ part G (Z \ {y}) m1 := fun x hx => ReflTransGen.trans h3 (q2 hx)
    have h5 := hmin _ (whole_part _ _) q1 h4 (p1.trans Set.sdiff_subset)
    exact n1 (by rw [h5]; exact hy)
  have adj : ∀ m, m ∈ Z → y ∉ part G (Z \ {y}) m → ∃ x ∈ part G (Z \ {y}) m, G.Adj x y := by
    intro m hm hn
    obtain ⟨x, hx, t, ht, htn, hxt⟩ := (hZ.joined hm hy).leaves (mem_part (Z \ {y}) m) hn
    have : t = y := by
      by_contra hne
      exact htn (part_closed hx ⟨ht, hne⟩ hxt)
    exact ⟨x, hx, this ▸ hxt⟩
  obtain ⟨x1, hx1, a1⟩ := adj m1 (z1 hm1) n1
  obtain ⟨x2, hx2, a2⟩ := adj m2 (z2 hm2) n2
  refine ⟨_, _, whole_part _ _, whole_part _ _, q1, q2, hdis, n1, n2, ?_, ⟨x1, hx1, a1⟩,
    ⟨x2, hx2, a2⟩⟩
  refine hmin _ ((whole_part _ _).union ((whole_part _ _).union (whole_single y) hx2 rfl a2) hx1
    (Or.inr rfl) a1) (q1.trans Set.subset_union_left)
    ((q2.trans Set.subset_union_left).trans Set.subset_union_right) ?_
  exact Set.union_subset (p1.trans Set.sdiff_subset)
    (Set.union_subset (p2.trans Set.sdiff_subset) (Set.singleton_subset_iff.2 hy))

/-- **Three sets that pairwise reach each other through their own colours can be enlarged to three
sets that touch each other.** -/
theorem three_parts [Finite V] {X M₁ M₂ M₃ W₁ W₂ W₃ : Set V} (h1 : Whole G M₁) (h2 : Whole G M₂)
    (h3 : Whole G M₃) (x1 : Disjoint M₁ X) (x2 : Disjoint M₂ X) (x3 : Disjoint M₃ X)
    (d12 : Disjoint M₁ M₂) (d13 : Disjoint M₁ M₃) (d23 : Disjoint M₂ M₃)
    (w1 : Disjoint W₁ X) (w2 : Disjoint W₂ X) (w3 : Disjoint W₃ X)
    (w12 : Disjoint W₁ W₂) (w13 : Disjoint W₁ W₃) (w23 : Disjoint W₂ W₃)
    (o12 : Disjoint W₁ M₂) (o13 : Disjoint W₁ M₃) (o21 : Disjoint W₂ M₁) (o23 : Disjoint W₂ M₃)
    (o31 : Disjoint W₃ M₁) (o32 : Disjoint W₃ M₂) {a₁ a₂ a₃ : V} (m1 : a₁ ∈ M₁) (m2 : a₂ ∈ M₂)
    (m3 : a₃ ∈ M₃) (c1 : a₁ ∈ W₁)
    (j12 : Joined G (W₁ ∪ W₂) a₁ a₂) (j31 : Joined G (W₃ ∪ W₁) a₃ a₁)
    (j32 : Joined G (W₃ ∪ W₂) a₃ a₂) :
    ∃ T₁ T₂ T₃ : Set V, Whole G T₁ ∧ Whole G T₂ ∧ Whole G T₃ ∧ M₁ ⊆ T₁ ∧ M₂ ⊆ T₂ ∧ M₃ ⊆ T₃ ∧
      Disjoint T₁ X ∧ Disjoint T₂ X ∧ Disjoint T₃ X ∧ Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧
      Disjoint T₂ T₃ ∧ (∃ x ∈ T₁, ∃ y ∈ T₂, G.Adj x y) ∧ (∃ x ∈ T₁, ∃ y ∈ T₃, G.Adj x y) ∧
      ∃ x ∈ T₂, ∃ y ∈ T₃, G.Adj x y := by
  classical
  -- a smallest connected set around `M₁` and `M₂`
  let Ok : Set V → Prop := fun Z => Whole G Z ∧ M₁ ⊆ Z ∧ M₂ ⊆ Z ∧ Z ⊆ (M₁ ∪ M₂) ∪ (W₁ ∪ W₂)
  have hex : {Z | Ok Z}.Nonempty := by
    refine ⟨M₁ ∪ part G (W₁ ∪ W₂) a₁ ∪ M₂, ?_, ?_, ?_, ?_⟩
    · exact (h1.union_of_mem (whole_part _ _) m1 (mem_part _ _)).union_of_mem h2 (Or.inr j12) m2
    · exact Set.subset_union_left.trans Set.subset_union_left
    · exact Set.subset_union_right
    · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact Set.subset_union_left.trans Set.subset_union_left
      · exact (part_subset (show a₁ ∈ W₁ ∪ W₂ from Or.inl c1)).trans Set.subset_union_right
      · exact Set.subset_union_right.trans Set.subset_union_left
  obtain ⟨Z, ⟨hZ, z1, z2, z3⟩, hmin⟩ := Set.Finite.exists_minimal (Set.toFinite {Z | Ok Z}) hex
  have hmin' : ∀ Z', Whole G Z' → M₁ ⊆ Z' → M₂ ⊆ Z' → Z' ⊆ Z → Z' = Z := fun Z' a b c d =>
    Set.Subset.antisymm d (hmin ⟨a, b, c, d.trans z3⟩ d)
  have zX : Disjoint Z X := Set.disjoint_of_subset_left z3
    (Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨x1, x2⟩,
      Set.disjoint_union_left.2 ⟨w1, w2⟩⟩)
  have zW : Disjoint Z W₃ := Set.disjoint_of_subset_left z3
    (Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨o31.symm, o32.symm⟩,
      Set.disjoint_union_left.2 ⟨w13, w23⟩⟩)
  have zM : Disjoint Z M₃ := Set.disjoint_of_subset_left z3
    (Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨d13, d23⟩,
      Set.disjoint_union_left.2 ⟨o13, o23⟩⟩)
  have hM3 : M₃ ⊆ (Z ∪ X)ᶜ := fun x hx h => h.elim (fun h => Set.disjoint_left.1 zM h hx)
    fun h => Set.disjoint_left.1 x3 hx h
  have t3 := part_subset (G := G) (hM3 m3)
  have t3M := subset_part h3 m3 hM3
  have reach : ∀ {W : Set V} {a : V}, Disjoint W X → a ∈ Z → Joined G (W₃ ∪ W) a₃ a →
      ∃ x ∈ part G (Z ∪ X)ᶜ a₃, ∃ y ∈ Z, y ∈ W ∧ G.Adj y x := by
    intro W a hW ha hj
    obtain ⟨x, hx, y, hy, hyn, hxy⟩ := hj.leaves (mem_part (Z ∪ X)ᶜ a₃) fun h => t3 h (Or.inl ha)
    have hyX : y ∉ X := fun h => hy.elim (fun h' => Set.disjoint_left.1 w3 h' h)
      fun h' => Set.disjoint_left.1 hW h' h
    have hyZ : y ∈ Z := by
      by_contra hc
      exact hyn (part_closed hx (fun h => h.elim hc hyX) hxy)
    exact ⟨x, hx, y, hyZ, hy.resolve_left fun h => Set.disjoint_left.1 zW hyZ h, hxy.symm⟩
  obtain ⟨u1, hu1, y1, hy1Z, hy1, e1⟩ := reach w1 (z1 m1) j31
  obtain ⟨u2, hu2, y2, hy2Z, hy2, e2⟩ := reach w2 (z2 m2) j32
  have finish : ∀ D₁ D₂ : Set V, Whole G D₁ → Whole G D₂ → M₁ ⊆ D₁ → M₂ ⊆ D₂ → Disjoint D₁ D₂ →
      D₁ ⊆ Z → D₂ ⊆ Z → (∃ x ∈ D₁, ∃ y ∈ D₂, G.Adj x y) →
      ((y1 ∈ D₁ ∧ y2 ∈ D₂) ∨ (y2 ∈ D₁ ∧ y1 ∈ D₂)) →
      ∃ T₁ T₂ T₃ : Set V, Whole G T₁ ∧ Whole G T₂ ∧ Whole G T₃ ∧ M₁ ⊆ T₁ ∧ M₂ ⊆ T₂ ∧ M₃ ⊆ T₃ ∧
      Disjoint T₁ X ∧ Disjoint T₂ X ∧ Disjoint T₃ X ∧ Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧
      Disjoint T₂ T₃ ∧ (∃ x ∈ T₁, ∃ y ∈ T₂, G.Adj x y) ∧ (∃ x ∈ T₁, ∃ y ∈ T₃, G.Adj x y) ∧
      ∃ x ∈ T₂, ∃ y ∈ T₃, G.Adj x y := by
    intro D₁ D₂ g1 g2 s1 s2 hd i1 i2 had hy
    have dT : Disjoint Z (part G (Z ∪ X)ᶜ a₃) :=
      Set.disjoint_left.2 fun x hx h => t3 h (Or.inl hx)
    refine ⟨D₁, D₂, _, g1, g2, whole_part _ _, s1, s2, t3M, Set.disjoint_of_subset_left i1 zX,
      Set.disjoint_of_subset_left i2 zX, Set.disjoint_left.2 fun x hx h => t3 hx (Or.inr h), hd,
      Set.disjoint_of_subset_left i1 dT, Set.disjoint_of_subset_left i2 dT, had, ?_, ?_⟩
    · rcases hy with ⟨a, _⟩ | ⟨a, _⟩
      · exact ⟨y1, a, u1, hu1, e1⟩
      · exact ⟨y2, a, u2, hu2, e2⟩
    · rcases hy with ⟨_, a⟩ | ⟨_, a⟩
      · exact ⟨y2, a, u2, hu2, e2⟩
      · exact ⟨y1, a, u1, hu1, e1⟩
  have hne : y1 ≠ y2 := fun h => Set.disjoint_left.1 w12 hy1 (h ▸ hy2)
  have y1M2 : y1 ∉ M₂ := Set.disjoint_left.1 o12 hy1
  have y2M1 : y2 ∉ M₁ := Set.disjoint_left.1 o21 hy2
  -- cut at a vertex outside `M₁` and `M₂`, and give that vertex to the right side
  have atCut : ∀ y ∈ Z, y ∉ M₁ → y ∉ M₂ → (y = y1 ∨ (y1 ∈ M₁ ∧ (y = y2 ∨ y2 ∈ M₂))) →
      ∃ T₁ T₂ T₃ : Set V, Whole G T₁ ∧ Whole G T₂ ∧ Whole G T₃ ∧ M₁ ⊆ T₁ ∧ M₂ ⊆ T₂ ∧ M₃ ⊆ T₃ ∧
      Disjoint T₁ X ∧ Disjoint T₂ X ∧ Disjoint T₃ X ∧ Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧
      Disjoint T₂ T₃ ∧ (∃ x ∈ T₁, ∃ y ∈ T₂, G.Adj x y) ∧ (∃ x ∈ T₁, ∃ y ∈ T₃, G.Adj x y) ∧
      ∃ x ∈ T₂, ∃ y ∈ T₃, G.Adj x y := by
    intro y hy n1 n2 hcase
    obtain ⟨D₁, D₂, g1, g2, s1, s2, hd, k1, k2, hU, ⟨b1, hb1, r1⟩, b2, hb2, r2⟩ :=
      cut_at h1 h2 hZ z1 z2 hmin' hy n1 n2
    have i1 : D₁ ⊆ Z := by rw [← hU]; exact Set.subset_union_left
    have i2 : D₂ ∪ {y} ⊆ Z := by rw [← hU]; exact Set.subset_union_right
    have right := finish D₁ (D₂ ∪ {y}) g1 (g2.union (whole_single y) hb2 rfl r2) s1
      (s2.trans Set.subset_union_left)
      (Set.disjoint_union_right.2 ⟨hd, Set.disjoint_singleton_right.2 k1⟩) i1 i2
      ⟨b1, hb1, y, Or.inr rfl, r1⟩
    have left := finish (D₁ ∪ {y}) D₂ (g1.union (whole_single y) hb1 rfl r1) g2
      (s1.trans Set.subset_union_left) s2
      (Set.disjoint_union_left.2 ⟨hd, Set.disjoint_singleton_left.2 k2⟩)
      (Set.union_subset i1 (Set.singleton_subset_iff.2 hy)) (Set.subset_union_left.trans i2)
      ⟨y, Or.inr rfl, b2, hb2, r2.symm⟩
    rcases hcase with rfl | ⟨a, rfl | a'⟩
    · have : y2 ∈ D₁ ∪ (D₂ ∪ {y}) := by rw [hU]; exact hy2Z
      rcases this with h | h | h
      · exact right (Or.inr ⟨h, Or.inr rfl⟩)
      · exact left (Or.inl ⟨Or.inr rfl, h⟩)
      · exact absurd h.symm hne
    · exact right (Or.inl ⟨s1 a, Or.inr rfl⟩)
    · exact right (Or.inl ⟨s1 a, Or.inl (s2 a')⟩)
  by_cases b1 : y1 ∈ M₁
  · by_cases b2 : y2 ∈ M₂
    · by_cases hall : Z ⊆ M₁ ∪ M₂
      · obtain ⟨x, hx, y, hy, hyn, hxy⟩ := (hZ.joined (z1 m1) (z2 m2)).leaves m1
          fun h => Set.disjoint_left.1 d12 h m2
        exact finish M₁ M₂ h1 h2 subset_rfl subset_rfl d12 z1 z2
          ⟨x, hx, y, (hall hy).resolve_left hyn, hxy⟩ (Or.inl ⟨b1, b2⟩)
      · obtain ⟨y, hy, hyn⟩ := Set.not_subset.1 hall
        exact atCut y hy (fun h => hyn (Or.inl h)) (fun h => hyn (Or.inr h)) (Or.inr ⟨b1, Or.inr b2⟩)
    · exact atCut y2 hy2Z y2M1 b2 (Or.inr ⟨b1, Or.inl rfl⟩)
  · exact atCut y1 hy1Z b1 y1M2 (Or.inl rfl)

theorem minor_of_five {S₀ S₁ S₂ S₃ S₄ : Set V}
    (c0 : Whole G S₀) (c1 : Whole G S₁) (c2 : Whole G S₂) (c3 : Whole G S₃) (c4 : Whole G S₄)
    (d01 : Disjoint S₀ S₁) (d02 : Disjoint S₀ S₂) (d03 : Disjoint S₀ S₃) (d04 : Disjoint S₀ S₄)
    (d12 : Disjoint S₁ S₂) (d13 : Disjoint S₁ S₃) (d14 : Disjoint S₁ S₄) (d23 : Disjoint S₂ S₃)
    (d24 : Disjoint S₂ S₄) (d34 : Disjoint S₃ S₄)
    (a01 : ∃ x ∈ S₀, ∃ y ∈ S₁, G.Adj x y) (a02 : ∃ x ∈ S₀, ∃ y ∈ S₂, G.Adj x y)
    (a03 : ∃ x ∈ S₀, ∃ y ∈ S₃, G.Adj x y) (a04 : ∃ x ∈ S₀, ∃ y ∈ S₄, G.Adj x y)
    (a12 : ∃ x ∈ S₁, ∃ y ∈ S₂, G.Adj x y) (a13 : ∃ x ∈ S₁, ∃ y ∈ S₃, G.Adj x y)
    (a14 : ∃ x ∈ S₁, ∃ y ∈ S₄, G.Adj x y) (a23 : ∃ x ∈ S₂, ∃ y ∈ S₃, G.Adj x y)
    (a24 : ∃ x ∈ S₂, ∃ y ∈ S₄, G.Adj x y) (a34 : ∃ x ∈ S₃, ∃ y ∈ S₄, G.Adj x y) :
    HasCliqueMinor G 5 := by
  have sw : ∀ {S T : Set V}, (∃ x ∈ S, ∃ y ∈ T, G.Adj x y) → ∃ x ∈ T, ∃ y ∈ S, G.Adj x y :=
    fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.symm⟩
  refine ⟨![S₀, S₁, S₂, S₃, S₄], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> (apply Whole.connected; assumption)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (apply Disjoint.symm; assumption)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (apply sw; assumption)

end Parts

/-! ## 5. Three shortest paths -/

section Geodesics

variable {V : Type} {G : SimpleGraph V}

theorem joined_along {S : Set V} {p : ℕ → V} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → G.Adj (p k) (p (k + 1)) ∧ p (k + 1) ∈ S) :
    Joined G S (p a) (p b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ b hab ih =>
    exact ReflTransGen.tail (ih fun k h1 h2 => h k h1 (by omega)) (h b hab (by omega))

theorem whole_segment {p : ℕ → V} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → G.Adj (p k) (p (k + 1))) :
    Whole G {x | ∃ k, a ≤ k ∧ k ≤ b ∧ x = p k} := by
  refine ⟨p a, ⟨a, le_rfl, hab, rfl⟩, ?_⟩
  rintro _ ⟨k, h1, h2, rfl⟩
  exact joined_along h1 fun l h3 h4 => ⟨h l h3 (by omega), l + 1, by omega, by omega, rfl⟩

/-- **Three shortest paths with a colour each give a `K₅` minor.** The colours are disjoint, path `i`
meets colour `i` and no other, no shortest path meets two colours, and two colours are joined inside
their union. -/
theorem minor_of_geodesics [Finite V] {H : V → V → Prop} (hH : ∀ a b, H a b → G.Adj a b)
    {p : Fin 3 → ℕ → V} {n : ℕ} {W : Fin 3 → Set V} {u v : V} (p0 : ∀ i, p i 0 = u)
    (pn : ∀ i, p i n = v) (step : ∀ i k, k < n → H (p i k) (p i (k + 1)))
    (short : ∀ (q : ℕ → V) m, q 0 = u → q m = v → (∀ k < m, H (q k) (q (k + 1))) → n ≤ m)
    (cross : ∀ q : ℕ → V, q 0 = u → q n = v → (∀ k < n, H (q k) (q (k + 1))) → ∀ i j, i ≠ j →
      (∀ k ≤ n, q k ∉ W i) ∨ ∀ k ≤ n, q k ∉ W j)
    (dW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (off : ∀ i j, i ≠ j → ∀ k ≤ n, p i k ∉ W j)
    (hit : ∀ i, ∃ k ≤ n, p i k ∈ W i) (uv : G.Adj u v)
    (link : ∀ i j, i ≠ j → ∀ k ≤ n, ∀ l ≤ n, p i k ∈ W i → p j l ∈ W j →
      Joined G (W i ∪ W j) (p i k) (p j l)) : HasCliqueMinor G 5 := by
  classical
  -- first and last place where path `i` meets its colour
  have hfl : ∀ i, ∃ a b, a ≤ b ∧ b ≤ n ∧ p i a ∈ W i ∧ p i b ∈ W i ∧
      (∀ k < a, p i k ∉ W i) ∧ ∀ k ≤ n, b < k → p i k ∉ W i := by
    intro i
    obtain ⟨k, hk, hkW⟩ := hit i
    let K := (range (n + 1)).filter fun k => p i k ∈ W i
    have hK : K.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hkW⟩⟩
    have m1 := Finset.mem_filter.1 (K.min'_mem hK)
    have m2 := Finset.mem_filter.1 (K.max'_mem hK)
    have h1 := Finset.mem_range.1 m2.1
    refine ⟨K.min' hK, K.max' hK, K.min'_le _ (K.max'_mem hK), by omega, m1.2, m2.2, ?_, ?_⟩
    · intro l hl hlW
      have h2 := Finset.mem_range.1 m1.1
      have := K.min'_le l (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hlW⟩)
      omega
    · intro l hl hl' hlW
      have := K.le_max' l (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hlW⟩)
      omega
  choose lo hi lohi hin loW hiW before after using hfl
  have other : ∀ i : Fin 3, ∃ j, j ≠ i := by decide
  have huW : ∀ i, u ∉ W i := fun i => by
    obtain ⟨j, hj⟩ := other i
    rw [← p0 j]; exact off j i hj 0 (by omega)
  have hvW : ∀ i, v ∉ W i := fun i => by
    obtain ⟨j, hj⟩ := other i
    rw [← pn j]; exact off j i hj n le_rfl
  have lo0 : ∀ i, 0 < lo i := fun i => by
    by_contra h
    have h0 : lo i = 0 := by omega
    have := loW i; rw [h0, p0] at this; exact huW i this
  have hi0 : ∀ i, hi i < n := fun i => by
    by_contra h
    have h0 : hi i = n := by have := hin i; omega
    have := hiW i; rw [h0, pn] at this; exact hvW i this
  -- follow one path up to a common vertex and then another
  have splice : ∀ i j a b, a ≤ n → b ≤ n → p i a = p j b →
      ∃ q : ℕ → V, q 0 = u ∧ q (a + (n - b)) = v ∧
        (∀ k < a + (n - b), H (q k) (q (k + 1))) ∧ (∀ k ≤ a, q k = p i k) ∧
        ∀ k, a < k → q k = p j (k - a + b) := by
    intro i j a b ha hb hab
    refine ⟨fun k => if k ≤ a then p i k else p j (k - a + b), by simp [p0], ?_, ?_,
      fun k hk => by simp [hk], fun k hk => by simp [show ¬ k ≤ a by omega]⟩
    · by_cases h : n - b = 0
      · simp only [h, add_zero, le_refl, ite_true]
        rw [hab, show b = n by omega, pn]
      · simp only [show ¬ (a + (n - b) ≤ a) by omega, ite_false]
        rw [show a + (n - b) - a + b = n by omega, pn]
    · intro k hk
      by_cases h1 : k + 1 ≤ a
      · simp only [show k ≤ a by omega, h1, ite_true]; exact step i k (by omega)
      · by_cases h2 : k = a
        · subst h2
          simp only [le_refl, h1, ite_true, ite_false]
          rw [hab, show k + 1 - k + b = b + 1 by omega]; exact step j b (by omega)
        · simp only [show ¬ k ≤ a by omega, h1, ite_false]
          rw [show k + 1 - a + b = k - a + b + 1 by omega]; exact step j _ (by omega)
  have level : ∀ i j a b, a ≤ n → b ≤ n → p i a = p j b → a = b := by
    intro i j a b ha hb hab
    obtain ⟨q, h1, h2, h3, _⟩ := splice i j a b ha hb hab
    obtain ⟨q', h1', h2', h3', _⟩ := splice j i b a hb ha hab.symm
    have g1 := short q _ h1 h2 h3
    have g2 := short q' _ h1' h2' h3'
    omega
  have side : ∀ i j, i ≠ j → ∀ a ≤ n, p i a = p j a → a < lo i ∨ hi j < a := by
    intro i j hij a ha hab
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := splice i j a a ha ha hab
    rw [show a + (n - a) = n by omega] at h2 h3
    rcases cross q h1 h2 h3 i j hij with h | h
    · left
      by_contra hc
      exact h (lo i) (by omega) (by rw [h4 _ (by omega)]; exact loW i)
    · right
      by_contra hc
      have hja : hi j ≠ a := fun he => off i j hij a ha (by rw [hab, ← he]; exact hiW j)
      refine h (hi j) (hin j) ?_
      rw [h5 _ (by omega), show hi j - a + a = hi j by omega]; exact hiW j
  have crossing : ∀ i j, i ≠ j → ∀ a b, a ≤ n → b ≤ n → p i a = p j b →
      a = b ∧ ((a < lo i ∧ a < lo j) ∨ (hi i < a ∧ hi j < a)) := by
    intro i j hij a b ha hb hab
    have h1 := level i j a b ha hb hab
    subst h1
    have h2 := side i j hij a ha hab
    have h3 := side j i hij.symm a ha hab.symm
    have h4 := lohi i; have h5 := lohi j
    refine ⟨rfl, ?_⟩
    omega
  let U : Set V := {x | ∃ i k, k < lo i ∧ x = p i k}
  let Z : Set V := {x | ∃ i k, hi i < k ∧ k ≤ n ∧ x = p i k}
  let M : Fin 3 → Set V := fun i => {x | ∃ k, lo i ≤ k ∧ k ≤ hi i ∧ x = p i k}
  have adj : ∀ i k, k < n → G.Adj (p i k) (p i (k + 1)) := fun i k hk => hH _ _ (step i k hk)
  have wU : Whole G U := by
    refine ⟨u, ⟨0, 0, lo0 0, (p0 0).symm⟩, ?_⟩
    rintro _ ⟨i, k, hk, rfl⟩
    rw [← p0 i]
    have := hin i; have := lohi i
    exact joined_along (p := p i) (Nat.zero_le k) fun l _ hl =>
      ⟨adj i l (by omega), i, l + 1, by omega, rfl⟩
  have wZ : Whole G Z := by
    refine ⟨v, ⟨0, n, hi0 0, le_rfl, (pn 0).symm⟩, ?_⟩
    rintro _ ⟨i, k, hk, hk', rfl⟩
    rw [← pn i]
    exact (Joined.symm (S := Z) ⟨i, k, hk, hk', rfl⟩ (joined_along (p := p i) hk' fun l h1 hl =>
      ⟨adj i l (by omega), i, l + 1, by omega, by omega, rfl⟩)).1
  have wM : ∀ i, Whole G (M i) := fun i => by
    have := hi0 i
    exact whole_segment (lohi i) fun k _ hk => adj i k (by omega)
  have dUZ : Disjoint U Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, k, hk, rfl⟩ ⟨j, l, hl, hl', h⟩
    have h1 := lohi i; have h2 := hin i; have h4 := lohi j
    by_cases hij : i = j
    · subst hij
      have := level i i k l (by omega) hl' h; omega
    · have := crossing i j hij k l (by omega) hl' h; omega
  have dMU : ∀ j, Disjoint (M j) U := by
    intro j
    rw [Set.disjoint_right]
    rintro _ ⟨i, k, hk, rfl⟩ ⟨l, hl, hl', h⟩
    have h1 := lohi i; have h2 := hin i; have h4 := hin j
    by_cases hij : i = j
    · subst hij
      have := level i i k l (by omega) (by omega) h; omega
    · have := crossing i j hij k l (by omega) (by omega) h; omega
  have dMZ : ∀ j, Disjoint (M j) Z := by
    intro j
    rw [Set.disjoint_right]
    rintro _ ⟨i, k, hk, hk', rfl⟩ ⟨l, hl, hl', h⟩
    have h1 := lohi i; have h2 := hin i; have h4 := hin j
    by_cases hij : i = j
    · subst hij
      have := level i i k l (by omega) (by omega) h; omega
    · have := crossing i j hij k l (by omega) (by omega) h; omega
  have dMM : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨k, hk, hk', rfl⟩ ⟨l, hl, hl', h⟩
    have h2 := hin i; have h4 := hin j
    have := crossing i j hij k l (by omega) (by omega) h; omega
  have dWU : ∀ i, Disjoint (W i) U := by
    intro i
    rw [Set.disjoint_right]
    rintro _ ⟨j, k, hk, rfl⟩ h
    have h1 := lohi j; have h2 := hin j
    by_cases hij : j = i
    · subst hij; exact before j k hk h
    · exact off j i hij k (by omega) h
  have dWZ : ∀ i, Disjoint (W i) Z := by
    intro i
    rw [Set.disjoint_right]
    rintro _ ⟨j, k, hk, hk', rfl⟩ h
    by_cases hij : j = i
    · subst hij; exact after j k hk' hk h
    · exact off j i hij k hk' h
  have dWM : ∀ i j, i ≠ j → Disjoint (W i) (M j) := by
    intro i j hij
    rw [Set.disjoint_right]
    rintro _ ⟨k, hk, hk', rfl⟩ h
    have h2 := hin j
    exact off j i hij.symm k (by omega) h
  have inM : ∀ i, p i (lo i) ∈ M i := fun i => ⟨lo i, le_rfl, lohi i, rfl⟩
  have lon : ∀ i, lo i ≤ n := fun i => (lohi i).trans (hin i)
  have lk : ∀ i j, i ≠ j → Joined G (W i ∪ W j) (p i (lo i)) (p j (lo j)) := fun i j hij =>
    link i j hij _ (lon i) _ (lon j) (loW i) (loW j)
  have dX : ∀ {S : Set V}, Disjoint S U → Disjoint S Z → Disjoint S (U ∪ Z) := fun h h' =>
    Set.disjoint_union_right.2 ⟨h, h'⟩
  obtain ⟨T₁, T₂, T₃, t1, t2, t3, s1, s2, s3, x1, x2, x3, d12, d13, d23, a12, a13, a23⟩ :=
    three_parts (X := U ∪ Z) (wM 0) (wM 1) (wM 2) (dX (dMU 0) (dMZ 0)) (dX (dMU 1) (dMZ 1))
      (dX (dMU 2) (dMZ 2)) (dMM 0 1 (by decide)) (dMM 0 2 (by decide)) (dMM 1 2 (by decide))
      (dX (dWU 0) (dWZ 0)) (dX (dWU 1) (dWZ 1)) (dX (dWU 2) (dWZ 2)) (dW 0 1 (by decide))
      (dW 0 2 (by decide)) (dW 1 2 (by decide)) (dWM 0 1 (by decide)) (dWM 0 2 (by decide))
      (dWM 1 0 (by decide)) (dWM 1 2 (by decide)) (dWM 2 0 (by decide)) (dWM 2 1 (by decide))
      (inM 0) (inM 1) (inM 2) (loW 0) (lk 0 1 (by decide)) (lk 2 0 (by decide))
      (lk 2 1 (by decide))
  have toU : ∀ i (T : Set V), M i ⊆ T → ∃ x ∈ U, ∃ y ∈ T, G.Adj x y := fun i T h => by
    have h1 := lo0 i; have h2 := lon i
    have h3 := adj i (lo i - 1) (by omega)
    rw [show lo i - 1 + 1 = lo i by omega] at h3
    exact ⟨_, ⟨i, lo i - 1, by omega, rfl⟩, _, h (inM i), h3⟩
  have toZ : ∀ i (T : Set V), M i ⊆ T → ∃ x ∈ Z, ∃ y ∈ T, G.Adj x y := fun i T h =>
    ⟨_, ⟨i, hi i + 1, by omega, hi0 i, rfl⟩, _, h ⟨hi i, lohi i, le_rfl, rfl⟩,
      (adj i (hi i) (hi0 i)).symm⟩
  have spl : ∀ {T : Set V}, Disjoint T (U ∪ Z) → Disjoint U T ∧ Disjoint Z T := fun h =>
    ⟨(Set.disjoint_union_right.1 h).1.symm, (Set.disjoint_union_right.1 h).2.symm⟩
  exact minor_of_five wU wZ t1 t2 t3 dUZ (spl x1).1 (spl x2).1 (spl x3).1 (spl x1).2 (spl x2).2
    (spl x3).2 d12 d13 d23
    ⟨u, ⟨0, 0, lo0 0, (p0 0).symm⟩, v, ⟨0, n, hi0 0, le_rfl, (pn 0).symm⟩, uv⟩
    (toU 0 _ s1) (toU 1 _ s2) (toU 2 _ s3) (toZ 0 _ s1) (toZ 1 _ s2) (toZ 2 _ s3) a12 a13 a23

end Geodesics

/-! ## 6. Closed walks of a signed multigraph -/

/-- A multigraph that asks each edge for equal or for different values at its ends. -/
structure Signed (V E : Type) where
  src : E → V
  tgt : E → V
  same : E → Bool

section Circuits

variable {V E : Type} (D : Signed V E)

/-- The edge `g` leads from `p` to `q` when its demand is met. -/
def Signed.Step (g : E) (p q : V × Bool) : Prop :=
  ((p.1 = D.src g ∧ q.1 = D.tgt g) ∨ (p.1 = D.tgt g ∧ q.1 = D.src g)) ∧ q.2 = (p.2 == D.same g)

variable {D}

theorem Signed.Step.symm {g : E} {p q : V × Bool} (h : D.Step g p q) : D.Step g q p := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩, ?_⟩
  rw [h2]; cases p.2 <;> cases D.same g <;> rfl

theorem Signed.Step.flip {g : E} {p q : V × Bool} (h : D.Step g p q) :
    D.Step g (flip p) (flip q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  change (!q.2) = ((!p.2) == D.same g)
  rw [h2]; cases p.2 <;> cases D.same g <;> rfl

theorem flip_flip' (p : V × Bool) : flip (flip p) = p := by simp [flip]

/-- A walk of `m` steps along edges whose demands are met. -/
def Signed.Walk (D : Signed V E) (m : ℕ) (x : ℕ → V × Bool) (g : ℕ → E) : Prop :=
  ∀ k < m, D.Step (g k) (x k) (x (k + 1))

theorem Signed.Walk.splice {m m' a b : ℕ} {x x' : ℕ → V × Bool} {g g' : ℕ → E}
    (h : D.Walk m x g) (h' : D.Walk m' x' g') (ha : a ≤ m) (hb : b ≤ m') (hab : x a = x' b) :
    D.Walk (a + (m' - b)) (fun k => if k ≤ a then x k else x' (k - a + b))
      (fun k => if k < a then g k else g' (k - a + b)) := by
  intro k hk
  by_cases h1 : k < a
  · simp only [h1, h1.le, show k + 1 ≤ a by omega, ite_true]; exact h k (by omega)
  · by_cases h2 : k = a
    · subst h2
      simp only [lt_irrefl, le_refl, show ¬ k + 1 ≤ k by omega, ite_true, ite_false]
      rw [hab, show k + 1 - k + b = b + 1 by omega, show k - k + b = b by omega]
      exact h' b (by omega)
    · simp only [h1, show ¬ k ≤ a by omega, show ¬ k + 1 ≤ a by omega, ite_false]
      rw [show k + 1 - a + b = k - a + b + 1 by omega]; exact h' _ (by omega)

theorem Signed.Walk.shift {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g) (a : ℕ) :
    D.Walk (m - a) (fun k => x (a + k)) fun k => g (a + k) := fun k hk =>
  h (a + k) (by omega)

theorem Signed.Walk.flip {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g) :
    D.Walk m (fun k => CommonAccount.flip (x k)) g := fun k hk => (h k hk).flip

theorem Signed.Walk.reverse {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g) :
    D.Walk m (fun k => x (m - k)) fun k => g (m - 1 - k) := fun k hk => by
  have := (h (m - 1 - k) (by omega)).symm
  rw [show m - 1 - k + 1 = m - k by omega] at this
  change D.Step (g (m - 1 - k)) (x (m - k)) (x (m - (k + 1)))
  rw [show m - (k + 1) = m - 1 - k by omega]; exact this

variable [Fintype E] [DecidableEq E]

/-- The edges whose demand the assignment `s` misses. -/
def Signed.missed (D : Signed V E) (s : V → Bool) : Finset E :=
  univ.filter fun g => (s (D.src g) == s (D.tgt g)) ≠ D.same g

theorem Signed.Step.agree {g : E} {p q : V × Bool} (h : D.Step g p q) (s : V → Bool) :
    (q.2 = s q.1 ↔ (p.2 = s p.1 ↔ g ∉ D.missed s)) := by
  obtain ⟨h1, h2⟩ := h
  simp only [Signed.missed, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  rw [h2]
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> cases p.2 <;> cases D.same g <;>
    cases s (D.src g) <;> cases s (D.tgt g) <;> decide

theorem Signed.Walk.agree {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g)
    (s : V → Bool) : ((x m).2 = s (x m).1 ↔
      ((x 0).2 = s (x 0).1 ↔ Even ((range m).filter fun k => g k ∈ D.missed s).card)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := (h m (by omega)).agree s
    rw [h1, ih fun k hk => h k (by omega), Finset.range_add_one, Finset.filter_insert]
    split_ifs with h2
    · rw [Finset.card_insert_of_notMem (by simp), Nat.even_add_one]; tauto
    · tauto

/-- A walk that never uses a missed edge keeps its agreement. -/
theorem Signed.Walk.agree_of {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g)
    {s : V → Bool} (h0 : (x 0).2 = s (x 0).1) (hg : ∀ k < m, g k ∉ D.missed s) :
    ∀ k ≤ m, (x k).2 = s (x k).1 := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    rw [(h k (by omega)).agree s]
    exact ⟨fun _ => hg k (by omega), fun _ => ih (by omega)⟩

/-- A way from one end of `e` to the opposite value at the other end, through all of `C` but `e`. -/
def Signed.Around (D : Signed V E) (C : Finset E) (e : E) (p q : V × Bool) : Prop :=
  ∃ x g, D.Walk (C.card - 1) x g ∧ x 0 = p ∧ x (C.card - 1) = flip q ∧
    (∀ k < C.card - 1, g k ∈ C ∧ g k ≠ e) ∧ ∀ h ∈ C, h ≠ e → ∃ k < C.card - 1, g k = h

theorem Signed.Around.flip {C : Finset E} {e : E} {p q : V × Bool} (h : D.Around C e p q) :
    D.Around C e (flip p) (flip q) := by
  obtain ⟨x, g, h1, h2, h3, h4⟩ := h
  exact ⟨_, g, h1.flip, by rw [h2], by rw [h3], h4⟩

theorem Signed.Around.symm {C : Finset E} {e : E} {p q : V × Bool} (h : D.Around C e p q) :
    D.Around C e q p := by
  obtain ⟨x, g, h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, h1.reverse.flip, by simp [h3], by simp [h2], fun k hk =>
    h4 _ (by omega), fun h hh hne => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h5 h hh hne
  exact ⟨C.card - 1 - 1 - k, by omega, by rw [← hk']; congr 1; omega⟩

/-- An edge set that one closed walk passes once, returning to the opposite value. -/
structure Signed.Circuit (D : Signed V E) [DecidableEq V] (C : Finset E) : Prop where
  odd : ∀ s, Odd (C ∩ D.missed s).card
  deg : ∀ z, (C.filter fun g => D.src g = z ∨ D.tgt g = z).card = 0 ∨
    (C.filter fun g => D.src g = z ∨ D.tgt g = z).card = 2
  around : ∀ e ∈ C, ∀ p q, D.Step e p q → D.Around C e p q

theorem Signed.Step.cases {e : E} {p q a b : V × Bool}
    (h : D.Step e p q) (h' : D.Step e a b) :
    (p = a ∧ q = b) ∨ (p = CommonAccount.flip a ∧ q = CommonAccount.flip b) ∨ (p = b ∧ q = a) ∨
      (p = CommonAccount.flip b ∧ q = CommonAccount.flip a) := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  simp only at h1 h2 h3 h4
  subst h2 h4
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases p2 <;> cases a2 <;> cases D.same e <;> simp [CommonAccount.flip]

/-- **Every closed walk that returns to the opposite value contains a circuit.** -/
theorem exists_circuit [DecidableEq V] (hl : ∀ g, D.src g ≠ D.tgt g) {m : ℕ} {x : ℕ → V × Bool}
    {g : ℕ → E} (h : D.Walk m x g) (hx : x m = flip (x 0)) :
    ∃ C ⊆ (range m).image g, D.Circuit C := by
  classical
  let L := (range m).image g
  have hex : ∃ m', ∃ x g, D.Walk m' x g ∧ x m' = flip (x 0) ∧ ∀ k < m', g k ∈ L :=
    ⟨m, x, g, h, hx, fun k hk => Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)⟩
  have hmin := fun m' => Nat.find_min hex (m := m')
  obtain ⟨y, c, hw, hy, hc⟩ := Nat.find_spec hex
  generalize Nat.find hex = n at hmin hw hy hc
  have hfl : ∀ p : V × Bool, p ≠ flip p := fun p hp => by
    have := congrArg Prod.snd hp; simp [flip] at this
  have n0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact hfl _ hy
  have dist : ∀ i j, i < j → j ≤ n → ¬ (i = 0 ∧ j = n) → (y i).1 ≠ (y j).1 := by
    intro i j hij hj hne hv
    by_cases hs : (y i).2 = (y j).2
    · have he : y i = y j := Prod.ext hv hs
      refine hmin (i + (n - j)) (by omega) ⟨_, _, hw.splice hw (by omega) hj he, ?_, ?_⟩
      · simp only [Nat.zero_le, ite_true]
        rw [← hy]
        split_ifs with h1
        · have h2 : n = j := by omega
          rw [show i + (n - j) = i by omega, he, h2]
        · congr 1; omega
      · intro k hk
        split_ifs <;> exact hc _ (by omega)
    · have he : y j = flip (y i) := by
        refine Prod.ext hv.symm ?_
        change (y j).2 = !(y i).2
        revert hs; cases (y i).2 <;> cases (y j).2 <;> decide
      refine hmin (j - i) (by omega) ⟨_, _, fun k hk => hw.shift i k (by omega), ?_, fun k hk =>
        hc _ (by omega)⟩
      simp only [add_zero]
      rw [← he]; congr 1; omega
  have yn : (y n).1 = (y 0).1 := by rw [hy]; rfl
  have inj : ∀ i j, i < n → j < n → (y i).1 = (y j).1 → i = j := by
    intro i j hi hj he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact dist i j h1 hj.le (by omega) he
    · exact dist j i h1 hi.le (by omega) he.symm
  have n1 : n ≠ 1 := by
    intro h1; subst h1
    have h2 := hw 0 (by omega)
    obtain ⟨h3, _⟩ := h2
    simp only [zero_add] at h3
    rw [yn] at h3
    rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
    · exact hl _ (a.symm.trans b)
    · exact hl _ (b.symm.trans a)
  have ends : ∀ k < n, ∀ z, (D.src (c k) = z ∨ D.tgt (c k) = z) ↔ ((y k).1 = z ∨ (y (k + 1)).1 = z) := by
    intro k hk z
    obtain ⟨⟨a, b⟩ | ⟨a, b⟩, _⟩ := hw k hk
    · rw [a, b]
    · rw [a, b]; exact Or.comm
  have cinj : ∀ i j, i < j → j < n → c i ≠ c j := by
    intro i j hij hj he
    have h1 := hw i (by omega)
    have h2 := hw j hj
    rw [← he] at h2
    have h3 : (y i).1 = (y j).1 ∨ ((y i).1 = (y (j + 1)).1 ∧ (y (i + 1)).1 = (y j).1) := by
      obtain ⟨⟨a, b⟩ | ⟨a, b⟩, _⟩ := h1 <;> obtain ⟨⟨a', b'⟩ | ⟨a', b'⟩, _⟩ := h2
      · left; rw [a, a']
      · right; exact ⟨by rw [a, b'], by rw [b, a']⟩
      · right; exact ⟨by rw [a, b'], by rw [b, a']⟩
      · left; rw [a, a']
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact absurd (inj i j (by omega) hj h3) (by omega)
    · have h5 : i = 0 ∧ j + 1 = n := by
        by_contra hc; exact dist i (j + 1) (by omega) (by omega) hc h3
      have h6 := inj (i + 1) j (by omega) hj h4
      obtain ⟨rfl, h7⟩ := h5
      subst h6
      have h8 := h1.2; have h9 := h2.2
      rw [h7, hy, h8] at h9
      revert h9
      change (!(y 0).2) = _ → False
      cases (y 0).2 <;> cases D.same (c 0) <;> decide
  have cinj' : Set.InjOn c (range n : Finset ℕ) := by
    intro i hi j hj he
    have hi := Finset.mem_range.1 hi; have hj := Finset.mem_range.1 hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact cinj i j h1 hj he
    · exact cinj j i h1 hi he.symm
  have hcard : ((range n).image c).card = n := by
    rw [Finset.card_image_of_injOn cinj', Finset.card_range]
  refine ⟨(range n).image c, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    exact hc k (Finset.mem_range.1 hk)
  · intro s
    have h1 := hw.agree s
    have h2 : (((range n).image c) ∩ D.missed s).card
        = ((range n).filter fun k => c k ∈ D.missed s).card := by
      rw [← Finset.filter_mem_eq_inter, Finset.filter_image, Finset.card_image_of_injOn]
      exact cinj'.mono fun k hk => (Finset.mem_filter.1 hk).1
    rw [h2, ← Nat.not_even_iff_odd]
    intro h3
    rw [hy] at h1
    simp only [h3, iff_true] at h1
    change ((!(y 0).2) = s (y 0).1 ↔ _) at h1
    revert h1
    cases (y 0).2 <;> cases s (y 0).1 <;> simp
  · intro z
    have h1 : (((range n).image c).filter fun g => D.src g = z ∨ D.tgt g = z).card
        = ((range n).filter fun k => (y k).1 = z ∨ (y (k + 1)).1 = z).card := by
      rw [Finset.filter_image, Finset.card_image_of_injOn]
      · congr 1
        exact Finset.filter_congr fun k hk => ends k (Finset.mem_range.1 hk) z
      · exact cinj'.mono fun k hk => (Finset.mem_filter.1 hk).1
    rw [h1]
    by_cases hz : ∃ i < n, (y i).1 = z
    · right
      obtain ⟨i, hi, rfl⟩ := hz
      have h2 : ((range n).filter fun k => (y k).1 = (y i).1 ∨ (y (k + 1)).1 = (y i).1)
          = {i, if i = 0 then n - 1 else i - 1} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, h3 | h3⟩
          · left; exact inj k i hk hi h3
          · right
            by_cases hk1 : k + 1 = n
            · rw [hk1, yn] at h3
              have := inj 0 i n0 hi h3
              rw [ite_eq_left this.symm]; omega
            · have := inj (k + 1) i (by omega) hi h3
              rw [ite_eq_right (by omega)]; omega
        · rintro (rfl | h3)
          · exact ⟨hi, Or.inl rfl⟩
          · split_ifs at h3 with h0
            · subst h0; subst h3
              refine ⟨by omega, Or.inr ?_⟩
              rw [show n - 1 + 1 = n by omega, yn]
            · subst h3
              refine ⟨by omega, Or.inr ?_⟩
              rw [show i - 1 + 1 = i by omega]
      rw [h2, Finset.card_pair]
      split_ifs <;> omega
    · left
      push Not at hz
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk h3
      have hk := Finset.mem_range.1 hk
      rcases h3 with h3 | h3
      · exact hz k hk h3
      · by_cases hk1 : k + 1 = n
        · rw [hk1, yn] at h3; exact hz 0 n0 h3
        · exact hz (k + 1) (by omega) h3
  · intro e he p q hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have hi := Finset.mem_range.1 hi
    have base : D.Around ((range n).image c) (c i) (y (i + 1)) (y i) := by
      have h1 := (hw.splice hw.flip le_rfl (Nat.zero_le n) hy).shift (i + 1)
      refine ⟨_, _, fun k hk => h1 k (by rw [hcard] at hk; omega), ?_, ?_, ?_, ?_⟩
      · simp only [add_zero, show i + 1 ≤ n by omega, ite_true]
      · rw [hcard]
        by_cases h0 : i = 0
        · subst h0
          simp only [show 0 + 1 + (n - 1) = n by omega, le_refl, ite_true]; exact hy
        · simp only [show ¬ (i + 1 + (n - 1) ≤ n) by omega, ite_false]
          congr 2; omega
      · intro k hk
        rw [hcard] at hk
        split_ifs with h2
        · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 h2), (cinj _ _ (by omega) h2).symm⟩
        · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)),
            cinj _ _ (by omega) (by omega)⟩
      · intro h hh hne
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hh
        have hj := Finset.mem_range.1 hj
        have hij : j ≠ i := fun h => hne (by rw [h])
        rw [hcard]
        rcases Nat.lt_or_gt_of_ne hij with h2 | h2
        · refine ⟨j + n - i - 1, by omega, ?_⟩
          simp only [show ¬ (i + 1 + (j + n - i - 1) < n) by omega, ite_false]
          congr 1; omega
        · refine ⟨j - i - 1, by omega, ?_⟩
          simp only [show i + 1 + (j - i - 1) < n by omega, ite_true]
          congr 1; omega
    rcases hpq.cases (hw i hi) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base.symm
    · exact base.symm.flip
    · exact base
    · exact base.flip

end Circuits

section Connect

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {D : Signed V E}

open Classical in
/-- All circuits. -/
noncomputable def Signed.circuits (D : Signed V E) : Finset (Finset E) := univ.filter D.Circuit

theorem mem_circuits {C : Finset E} : C ∈ D.circuits ↔ D.Circuit C := by
  simp [Signed.circuits]

theorem missed_normal (s : V → Bool) (c : Bool) :
    D.missed (fun z => s z == c) = D.missed s := by
  ext g
  simp only [Signed.missed, Finset.mem_filter, Finset.mem_univ, true_and]
  cases s (D.src g) <;> cases s (D.tgt g) <;> cases c <;> simp

/-- Two assignments that miss the same edges stay equal along a walk. -/
theorem Signed.Walk.same {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g)
    {s t : V → Bool} (hst : D.missed s = D.missed t) (h0 : s (x 0).1 = t (x 0).1) :
    ∀ k ≤ m, s (x k).1 = t (x k).1 := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    have h1 := (h k (by omega)).agree s
    have h2 := (h k (by omega)).agree t
    rw [ih (by omega), hst, ← h2] at h1
    revert h1
    cases (x (k + 1)).2 <;> cases s (x (k + 1)).1 <;> cases t (x (k + 1)).1 <;> decide

theorem eq_of_card_inter {C B : Finset E} {e g : E} (h : (C ∩ B).card = 1) (he : e ∈ C)
    (he' : e ∈ B) (hg : g ∈ C) (hg' : g ∈ B) : g = e := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have h1 : g ∈ C ∩ B := Finset.mem_inter.2 ⟨hg, hg'⟩
  have h2 : e ∈ C ∩ B := Finset.mem_inter.2 ⟨he, he'⟩
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

theorem chi_missed (s : V → Bool) (g : E) :
    chi (D.missed s) g = if (s (D.src g) == s (D.tgt g)) ≠ D.same g then 1 else 0 := by
  simp [chi, Signed.missed]

/-- The value that at least two of three agree on. -/
def most (t : Fin 3 → Bool) : Bool := (t 0 && t 1) || (t 0 && t 2) || (t 1 && t 2)

theorem most_eq : ∀ (t : Fin 3 → Bool) (i j : Fin 3) (b : Bool), i ≠ j → t i = b → t j = b →
    most t = b := by decide

theorem most_other : ∀ (t : Fin 3 → Bool) (i j : Fin 3), i ≠ j → t i ≠ most t → t j = most t := by
  decide

/-- **The core of a smallest system without a cover gives a `K₅` minor.** -/
theorem minor_of_triple [Finite V] {G : SimpleGraph V} (hG : ∀ g, G.Adj (D.src g) (D.tgt g))
    {r : ℕ} {e : E} {s : Fin 3 → V → Bool} {C : Fin 3 → Finset E}
    (h : Triple D.circuits D.missed r e s C) : HasCliqueMinor G 5 := by
  classical
  have hl : ∀ g, D.src g ≠ D.tgt g := fun g => (hG g).ne
  let u := D.src e
  let v := D.tgt e
  obtain ⟨t, hB, tu⟩ : ∃ t : Fin 3 → V → Bool, (∀ i, D.missed (t i) = D.missed (s i)) ∧
      ∀ i, t i u = true :=
    ⟨fun i z => s i z == s i u, fun i => missed_normal (s i) (s i u), fun i => by simp⟩
  obtain ⟨hshort, hmem, hcard, hleft, hright, _, hown, hsingle, hswap⟩ := h
  simp only [← hB] at hleft hown hsingle hswap
  have r0 : 0 < r := by rw [← hcard 0]; exact Finset.card_pos.2 ⟨e, hright 0⟩
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let j : V → Bool := fun z => most fun i => t i z
  have ju : j u = true := most_eq _ 0 1 true (by decide) (tu 0) (tu 1)
  have tv : ∀ i, t i v = !D.same e := by
    intro i
    have h1 := hleft i
    simp only [Signed.missed, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    change (t i u == t i v) ≠ _ at h1
    rw [tu i] at h1
    revert h1
    cases t i v <;> cases D.same e <;> decide
  have jv : j v = !D.same e := most_eq _ 0 1 _ (by decide) (tv 0) (tv 1)
  have he : D.Step e (u, true) (v, D.same e) := ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩
  -- the three walks
  have hw := fun i => (mem_circuits.1 (hmem i)).around e (hright i) _ _ he
  simp only [Signed.Around, hcard, Nat.add_sub_cancel] at hw
  choose y c hw hy0 hyn hc hcov using hw
  have hone : ∀ i k, i ≠ k → (C i ∩ D.missed (t k)).card = 1 := fun i k hik =>
    (hsingle (C i) (hmem i) (hcard i) i k hik).resolve_left (hown i)
  have hfree : ∀ i k, i ≠ k → ∀ l < n, c i l ∉ D.missed (t k) := fun i k hik l hl' hm =>
    (hc i l hl').2 (eq_of_card_inter (hone i k hik) (hright i) (hleft k) (hc i l hl').1 hm)
  have hy : ∀ i k, i ≠ k → ∀ l ≤ n, (y i l).2 = t k (y i l).1 := fun i k hik =>
    (hw i).agree_of (by rw [hy0]; exact (tu k).symm) (hfree i k hik)
  have two : ∀ i : Fin 3, ∃ a b, a ≠ b ∧ i ≠ a ∧ i ≠ b := by decide
  have hj : ∀ i, ∀ l ≤ n, (y i l).2 = j (y i l).1 := fun i l hl' => by
    obtain ⟨a, b, hab, ha, hb⟩ := two i
    exact (most_eq _ a b _ hab (hy i a ha l hl').symm (hy i b hb l hl').symm).symm
  let H : V → V → Prop := fun a b => ∃ g, D.Step g (a, j a) (b, j b)
  let W : Fin 3 → Set V := fun i => {z | t i z ≠ j z}
  -- closing a path with `e` gives a circuit
  have close : ∀ (q : ℕ → V) m, q 0 = u → q m = v → (∀ k < m, H (q k) (q (k + 1))) →
      ∃ g : ℕ → E, D.Walk m (fun k => (q k, j (q k))) g ∧
        ∃ A ∈ D.circuits, A ⊆ insert e ((range m).image g) := by
    intro q m h0 h1 h2
    have h2' : ∀ k, ∃ g, k < m → D.Step g (q k, j (q k)) (q (k + 1), j (q (k + 1))) := fun k => by
      by_cases hk : k < m
      · obtain ⟨g, hg⟩ := h2 k hk; exact ⟨g, fun _ => hg⟩
      · exact ⟨e, fun h => absurd h hk⟩
    choose g hg using h2'
    have w1 : D.Walk m (fun k => (q k, j (q k))) g := fun k hk => hg k hk
    have w2 : D.Walk 1 (fun k => if k = 0 then flip (v, D.same e) else flip (u, true))
        fun _ => e := fun k hk => by
      have : k = 0 := by omega
      subst this
      simpa using he.symm.flip
    have w3 := w1.splice w2 le_rfl (Nat.zero_le 1) (by simp [h1, jv, flip])
    obtain ⟨A, hA, hA'⟩ := exists_circuit hl w3 (by simp [h0, ju])
    refine ⟨g, w1, A, mem_circuits.2 hA', hA.trans ?_⟩
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    split_ifs with h3
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 h3))
    · exact Finset.mem_insert_self _ _
  have hdis : ∀ i k, i ≠ k → ∀ z, z ∈ W i → t k z = j z := fun i k hik z hz =>
    most_other (fun a => t a z) i k hik hz
  have huW : ∀ i, u ∉ W i := fun i h => h (by rw [tu, ju])
  have hWadj : ∀ i k, i ≠ k → ∀ z, z ∉ W i ∪ W k → t i z = t k z := fun i k _ z hz => by
    have h1 : t i z = j z := by by_contra h; exact hz (Or.inl h)
    have h2 : t k z = j z := by by_contra h; exact hz (Or.inr h)
    rw [h1, h2]
  refine minor_of_geodesics (H := H) (p := fun i k => (y i k).1) (n := n) (W := W) (u := u) (v := v)
    ?_ (fun i => by rw [hy0]) (fun i => by rw [hyn]; rfl) ?_ ?_ ?_ ?_ ?_ ?_ (hG e) ?_
  · rintro a b ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · simp only at h1 h2; rw [h1, h2]; exact hG g
    · simp only at h1 h2; rw [h1, h2]; exact (hG g).symm
  · intro i k hk
    refine ⟨c i k, ?_⟩
    have := hw i k hk
    rw [← hj i k hk.le, ← hj i (k + 1) hk]; exact this
  · intro q m h0 h1 h2
    obtain ⟨g, _, A, hA, hA'⟩ := close q m h0 h1 h2
    have h3 := hshort A hA
    have h4 := (Finset.card_le_card hA').trans (Finset.card_insert_le _ _)
    have h5 : ((range m).image g).card ≤ m := by simpa using Finset.card_image_le (s := range m) (f := g)
    omega
  · intro q h0 h1 h2 i k hik
    obtain ⟨g, hg, A, hA, hA'⟩ := close q n h0 h1 h2
    have h3 := hshort A hA
    have h5 : ((range n).image g).card ≤ n := by simpa using Finset.card_image_le (s := range n) (f := g)
    have h6 : e ∉ (range n).image g := fun h => by
      rw [Finset.insert_eq_of_mem h] at hA'
      have := Finset.card_le_card hA'; omega
    have h7 : (insert e ((range n).image g)).card ≤ n + 1 := by
      rw [Finset.card_insert_of_notMem h6]; omega
    have h8 : A = insert e ((range n).image g) := Finset.eq_of_subset_of_card_le hA' (h7.trans h3)
    have h9 : ∀ a, (A ∩ D.missed (t a)).card = 1 → ∀ l ≤ n, q l ∉ W a := by
      intro a ha l hl' hW
      have h10 := hg.agree_of (s := t a) (by simp only [h0]; rw [ju, tu]) (fun b hb hm => h6 (by
        have hb' : g b ∈ (range n).image g := Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)
        have := eq_of_card_inter ha (by rw [h8]; exact Finset.mem_insert_self _ _) (hleft a)
          (by rw [h8]; exact Finset.mem_insert_of_mem hb') hm
        rw [← this]; exact hb')) l hl'
      exact hW h10.symm
    exact (hsingle A hA (le_antisymm (by rw [h8]; exact h7) h3) i k hik).imp (h9 i) (h9 k)
  · intro i k hik
    exact Set.disjoint_left.2 fun z hz hz' => hz' (hdis i k hik z hz)
  · intro i k hik l hl' hW
    exact hW (by rw [← hy i k hik l hl', hj i l hl'])
  · intro i
    by_contra hno
    push Not at hno
    have h1 : ∀ l ≤ n, (y i l).2 = t i (y i l).1 := fun l hl' => by
      have h2 : t i (y i l).1 = j (y i l).1 := by by_contra h; exact hno l hl' h
      rw [h2, hj i l hl']
    have h3 : ∀ l < n, c i l ∉ D.missed (t i) := fun l hl' =>
      (((hw i l hl').agree (t i)).1 (h1 (l + 1) hl')).1 (h1 l hl'.le)
    refine hown i (Finset.card_eq_one.2 ⟨e, ?_⟩)
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, ha'⟩
      by_contra hne
      obtain ⟨l, hl', rfl⟩ := hcov i a ha hne
      exact h3 l hl' ha'
    · rintro rfl; exact ⟨hright i, hleft i⟩
  · -- exchange the two colours on one part of their union
    intro i k hik a ha b hb hWa hWb
    by_contra hnot
    let K : Set V := part G (W i ∪ W k) (y i a).1
    have hKW : K ⊆ W i ∪ W k := part_subset (G := G) (Or.inl hWa)
    have huK : u ∉ K := fun h => (hKW h).elim (huW i) (huW k)
    let T : V → Bool := fun z => if z ∈ K then t k z else t i z
    let T' : V → Bool := fun z => if z ∈ K then t i z else t k z
    have hT : ∀ z, (T z = t k z ∧ T' z = t i z) ∨ (T z = t i z ∧ T' z = t k z) := fun z => by
      by_cases hz : z ∈ K
      · left; simp [T, T', hz]
      · right; simp [T, T', hz]
    have cross : ∀ z z', G.Adj z z' → (T z = t k z ∧ T' z = t i z ∧ T z' = t k z' ∧ T' z' = t i z') ∨
        (T z = t i z ∧ T' z = t k z ∧ T z' = t i z' ∧ T' z' = t k z') := by
      intro z z' hzz
      by_cases hz : z ∈ K <;> by_cases hz' : z' ∈ K
      · left; simp [T, T', hz, hz']
      · left
        have h1 : z' ∉ W i ∪ W k := fun h => hz' (part_closed hz h hzz)
        have h2 := hWadj i k hik z' h1
        simp [T, T', hz, hz', h2]
      · left
        have h1 : z ∉ W i ∪ W k := fun h => hz (part_closed hz' h hzz.symm)
        have h2 := hWadj i k hik z h1
        simp [T, T', hz, hz', h2]
      · right; simp [T, T', hz, hz']
    have hsum : ∀ g, chi (D.missed T) g + chi (D.missed T') g
        = chi (D.missed (t i)) g + chi (D.missed (t k)) g := by
      intro g
      simp only [chi_missed]
      rcases cross _ _ (hG g) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [h1, h2, h3, h4, add_comm]
      · rw [h1, h2, h3, h4]
    have hTu : T u = true := by simp only [T, huK, ite_false]; exact tu i
    rcases hswap i k hik T T' hsum with h1 | h1
    · have h2 := (hw i).same h1 (by rw [hy0]; exact hTu.trans (tu i).symm) a ha
      have h3 : (y i a).1 ∈ K := mem_part _ _
      simp only [T, h3, ite_true] at h2
      exact hWa (by rw [← h2]; exact hdis i k hik _ hWa)
    · have h2 := (hw k).same h1 (by rw [hy0]; exact hTu.trans (tu k).symm) b hb
      have h3 : (y k b).1 ∉ K := hnot
      simp only [T, h3, ite_false] at h2
      exact hWb (by rw [← h2]; exact hdis k i hik.symm _ hWb)

end Connect

/-! ## 7. Merging and dropping edges -/

section Induct

/-- Move a cover along a map of the choices. -/
theorem Covered.carry {E S E' S' : Type} [DecidableEq E] [Fintype S] [DecidableEq E'] [Fintype S']
    {B : S → Finset E} {w : E → ℚ} {B' : S' → Finset E'} {w' : E' → ℚ} (h : Covered B' w')
    (φ : S' → S) (hφ : ∀ e, (∃ e', w' e' ≤ w e ∧ ∀ s, e ∈ B (φ s) → e' ∈ B' s) ∨
      (0 ≤ w e ∧ ∀ s, e ∉ B (φ s)) ∨ 1 ≤ w e) : Covered B w := by
  classical
  obtain ⟨μ, h0, h1, h2⟩ := h
  refine ⟨fun s => ∑ s', if φ s' = s then μ s' else 0,
    fun s => Finset.sum_nonneg fun s' _ => by split_ifs; exacts [h0 s', le_rfl], ?_, fun e => ?_⟩
  · rw [Finset.sum_comm]; simpa using h1
  · have h3 : ∑ s, (∑ s', if φ s' = s then μ s' else 0) * chi (B s) e
        = ∑ s', μ s' * chi (B (φ s')) e := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    rw [h3]
    rcases hφ e with ⟨e', h4, h5⟩ | ⟨h4, h5⟩ | h4
    · refine le_trans (Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (h0 s')) ((h2 e').trans h4)
      unfold chi
      by_cases a : e ∈ B (φ s')
      · simp [a, h5 s' a]
      · simp only [a, ite_false]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_zero fun s' _ => by rw [chi, ite_eq_right (h5 s'), mul_zero]]; exact h4
    · refine le_trans ?_ h4
      rw [← h1]
      exact Finset.sum_le_sum fun s' _ => mul_le_of_le_one_right (h0 s')
        (by unfold chi; split_ifs <;> norm_num)

variable {V E : Type}

/-- `D.Len w p q c`: some walk from `p` to `q` has total length `c`. -/
inductive Signed.Len (D : Signed V E) (w : E → ℚ) : V × Bool → V × Bool → ℚ → Prop
  | nil (p) : D.Len w p p 0
  | cons {p q r g c} : D.Step g p q → D.Len w q r c → D.Len w p r (w g + c)

/-- Every closed walk that returns to the opposite value has length at least one. -/
def Signed.Long (D : Signed V E) (w : E → ℚ) : Prop := ∀ p c, D.Len w p (flip p) c → 1 ≤ c

variable {D : Signed V E} {w : E → ℚ}

theorem Signed.Len.trans {p q r : V × Bool} {c c' : ℚ} (h : D.Len w p q c) (h' : D.Len w q r c') :
    D.Len w p r (c + c') := by
  induction h with
  | nil => simpa using h'
  | cons h1 _ ih => rw [add_assoc]; exact .cons h1 (ih h')

theorem Signed.Walk.len {m : ℕ} {x : ℕ → V × Bool} {g : ℕ → E} (h : D.Walk m x g) :
    D.Len w (x 0) (x m) (∑ k ∈ range m, w (g k)) := by
  induction m with
  | zero => simpa using Signed.Len.nil (x 0)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (ih fun k hk => h k (by omega)).trans ?_
    have := Signed.Len.cons (w := w) (h m (by omega)) (.nil _)
    rwa [add_zero] at this

theorem Signed.Len.walk {p q : V × Bool} {c : ℚ} (h : D.Len w p q c) (e₀ : E) :
    ∃ m x g, D.Walk m x g ∧ x 0 = p ∧ x m = q ∧ c = ∑ k ∈ range m, w (g k) := by
  induction h with
  | nil p => exact ⟨0, fun _ => p, fun _ => e₀, fun k hk => by omega, rfl, rfl, by simp⟩
  | @cons p q r g c h1 _ ih =>
    obtain ⟨m, x, g', h2, h3, h4, h5⟩ := ih
    refine ⟨m + 1, fun k => if k = 0 then p else x (k - 1), fun k => if k = 0 then g else g' (k - 1),
      fun k hk => ?_, by simp, by simp [h4], ?_⟩
    · by_cases h0 : k = 0
      · subst h0; simpa [h3] using h1
      · have := h2 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at this
        simpa [h0] using this
    · rw [Finset.sum_range_succ']; simp [h5, add_comm]

/-- Walks move along a map of the edges. -/
theorem Signed.Len.map {E' : Type} {D' : Signed V E'} (ι : E' → E)
    (h : ∀ g p q, D'.Step g p q → D.Step (ι g) p q) {p q : V × Bool} {c : ℚ}
    (hl : D'.Len (fun g => w (ι g)) p q c) : D.Len w p q c := by
  induction hl with
  | nil p => exact .nil p
  | cons h1 _ ih => exact .cons (h _ _ _ h1) ih

section Finite

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem mem_missed {g : E} {s : V → Bool} :
    g ∈ D.missed s ↔ (s (D.src g) == s (D.tgt g)) ≠ D.same g := by simp [Signed.missed]

theorem long_of_walks (hw : ∀ m x g, D.Walk m x g → x m = flip (x 0) →
    1 ≤ ∑ k ∈ range m, w (g k)) : D.Long w := by
  intro p c h
  have hne : ∃ _ : E, True := by
    by_contra hE
    push Not at hE
    have : p = flip p := by
      generalize hq : flip p = q at h
      cases h with
      | nil => rfl
      | @cons _ _ _ g _ _ _ => exact (hE g).elim
    have := congrArg Prod.snd this; simp [flip] at this
  obtain ⟨e₀, _⟩ := hne
  obtain ⟨m, x, g, h1, h2, h3, rfl⟩ := h.walk e₀
  exact hw m x g h1 (by rw [h3, h2])

theorem long_of_feasible (hl : ∀ g, D.src g ≠ D.tgt g) (hw : Feasible D.circuits w) : D.Long w := by
  refine long_of_walks fun m x g h1 h2 => ?_
  obtain ⟨C, hC, hC'⟩ := exists_circuit hl h1 h2
  refine (hw.long C (mem_circuits.2 hC')).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hC fun _ _ _ => hw.nonneg _).trans ?_
  rw [Finset.sum_comp w g]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
  have h4 : 1 ≤ ((range m).filter fun a => g a = g k).card :=
    Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, rfl⟩⟩
  rw [nsmul_eq_mul]
  exact le_mul_of_one_le_left (hw.nonneg _) (by exact_mod_cast h4)

theorem feasible_of_long (h0 : ∀ e, 0 ≤ w e) (h : D.Long w) : Feasible D.circuits w := by
  refine ⟨h0, fun C hC => ?_⟩
  have hc := mem_circuits.1 hC
  obtain ⟨e, he⟩ := Finset.card_pos.1 ((hc.odd fun _ => true).pos.trans_le
    (Finset.card_le_card Finset.inter_subset_left))
  have hs : D.Step e (D.src e, true) (D.tgt e, D.same e) := ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨x, g, h1, h2, h3, h4, h5⟩ := hc.around e he _ _ hs
  have h6' := h1.len (w := w)
  rw [h2, h3] at h6'
  have h6 := Signed.Len.cons hs.symm h6'
  have h7 : ∑ k ∈ range (C.card - 1), w (g k) = ∑ a ∈ C.erase e, w a := by
    have h8 : (range (C.card - 1)).image g = C.erase e := by
      ext a
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨(h4 k hk).2, (h4 k hk).1⟩
      · rintro ⟨a1, a2⟩; exact h5 a a2 a1
    rw [← h8, Finset.sum_image]
    exact Finset.card_image_iff.1 (by rw [h8, Finset.card_erase_of_mem he, Finset.card_range])
  rw [h7, Finset.add_sum_erase _ _ he] at h6
  have h9 := h _ _ h6
  exact h9

/-- The edges of `C` at `z`. -/
def Signed.at (D : Signed V E) (C : Finset E) (z : V) : Finset E :=
  C.filter fun g => D.src g = z ∨ D.tgt g = z

/-- Without loops, each edge is at two vertices. -/
theorem sum_at [Fintype V] (hl : ∀ g, D.src g ≠ D.tgt g) (C : Finset E) :
    ∑ z, (D.at C z).card = 2 * C.card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := C)
    (fun z g => D.src g = z ∨ D.tgt g = z)
  have h1 : ∀ g ∈ C, (Finset.bipartiteBelow (fun z g => D.src g = z ∨ D.tgt g = z) univ g).card = 2 := by
    intro g _
    rw [← Finset.card_pair (hl g)]
    congr 1; ext z; simp [Finset.bipartiteBelow, eq_comm]
  rw [Finset.sum_congr rfl h1] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  rw [mul_comm]; exact h

/-- When the sums on a family of circuits fix every vector, no vertex has one or two edges, and two
circuits that fill the graph have one size. -/
theorem shape_of_full [Fintype V] (hl : ∀ g, D.src g ≠ D.tgt g) {T : Finset (Finset E)}
    (hT : T ⊆ D.circuits) (hf : Full T) : (∀ C ∈ T, C ≠ univ) ∧
      ∀ C ∈ T, ∀ C' ∈ T, C ∪ C' = univ → C.card = C'.card := by
  have hdeg : ∀ C ∈ T, ∀ z, (D.at C z).card = 0 ∨ (D.at C z).card = 2 := fun C hC z =>
    (mem_circuits.1 (hT hC)).deg z
  have hbig : ∀ z, (D.at univ z).card ≠ 2 ∧ (D.at univ z).card ≠ 1 := by
    intro z
    have hin : ∀ C : Finset E, D.at C z = D.at univ z ∩ C := fun C => by
      ext g; simp only [Signed.at, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      exact And.comm
    constructor
    · intro h
      obtain ⟨a, b, hab, hz⟩ := Finset.card_eq_two.1 h
      have h1 := hf (fun g => (if g = a then 1 else 0) - if g = b then 1 else 0) fun C hC => by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have h2 := hdeg C hC z
        rw [hin, hz] at h2
        by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
        · simp [ha, hb]
        · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb] at h2; simp at h2
        · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb] at h2; simp at h2
        · simp [ha, hb]
      have h2 := congrFun h1 a
      simp [hab] at h2
    · intro h
      obtain ⟨a, hz⟩ := Finset.card_eq_one.1 h
      have h1 := hf (fun g => if g = a then 1 else 0) fun C hC => by
        rw [Finset.sum_ite_eq']
        have h2 := hdeg C hC z
        rw [hin, hz] at h2
        by_cases ha : a ∈ C
        · rw [Finset.singleton_inter_of_mem ha] at h2; simp at h2
        · simp [ha]
      have h2 := congrFun h1 a
      simp at h2
  constructor
  · intro C hC hu
    obtain ⟨e, he⟩ := Finset.card_pos.1 (((mem_circuits.1 (hT hC)).odd fun _ => true).pos.trans_le
      (Finset.card_le_card Finset.inter_subset_left))
    have h1 := hdeg C hC (D.src e)
    have h2 := hbig (D.src e)
    have h3 : 0 < (D.at C (D.src e)).card := Finset.card_pos.2 ⟨e, by simp [Signed.at, he]⟩
    rw [hu] at h1 h3; omega
  · intro C hC C' hC' hu
    have h1 : ∀ z, (D.at C z).card = (D.at C' z).card := by
      intro z
      have h2 := hdeg C hC z
      have h3 := hdeg C' hC' z
      have h4 := hbig z
      have h5 : D.at univ z = D.at C z ∪ D.at C' z := by
        rw [← hu]; simp [Signed.at, Finset.filter_union]
      have h6 := Finset.card_union_le (D.at C z) (D.at C' z)
      have h7 : (D.at C z).card ≤ (D.at univ z).card := by rw [h5]; exact Finset.card_le_card Finset.subset_union_left
      have h8 : (D.at C' z).card ≤ (D.at univ z).card := by rw [h5]; exact Finset.card_le_card Finset.subset_union_right
      rw [← h5] at h6
      omega
    have h2 := sum_at hl C
    have h3 := sum_at hl C'
    rw [Finset.sum_congr rfl fun z _ => h1 z, h3] at h2
    omega

end Finite

/-! Merging the two ends of an edge. -/

section Merge

variable [DecidableEq V]

/-- `v` moves to `u`. -/
def moveTo (u v z : V) : V := if z = v then u else z

/-- The graph with `v` moved to `u`. -/
def mergeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a b, G.Adj a b ∧ moveTo u v a = x ∧ moveTo u v b = y
  symm := ⟨fun _ _ ⟨h, a, b, h1, h2, h3⟩ => ⟨h.symm, b, a, h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem moveTo_ne {u v : V} (h : u ≠ v) (z : V) : moveTo u v z ≠ v := by
  unfold moveTo; split_ifs with h1
  · exact h
  · exact h1

theorem minor_of_merge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) {k : ℕ} (hk : 2 ≤ k)
    (h : HasCliqueMinor (mergeGraph G u v) k) : HasCliqueMinor G k := by
  obtain ⟨B, h1, h2, h3⟩ := h
  have hv : ∀ i, v ∉ B i := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨_, h0⟩
    have iso : ∀ y, ¬ (mergeGraph G u v).Adj v y := fun y ⟨_, a, _, _, h4, _⟩ =>
      moveTo_ne huv.ne a h4
    obtain ⟨x, hx, y, _, hxy⟩ := h3 i j hj
    obtain ⟨p⟩ := (h1 i).preconnected ⟨v, hi⟩ ⟨x, hx⟩
    cases p with
    | nil => exact iso _ hxy
    | cons h _ => exact iso _ h
  let A : Fin k → Set V := fun i => {z | moveTo u v z ∈ B i}
  have hBA : ∀ i, ∀ z ∈ B i, z ∈ A i := fun i z hz => by
    change moveTo u v z ∈ B i
    rw [moveTo, ite_eq_right (ne_of_mem_of_not_mem hz (hv i))]; exact hz
  have near : ∀ i z, z ∈ A i → Joined G (A i) (moveTo u v z) z ∧ Joined G (A i) z (moveTo u v z) := by
    intro i z hz
    by_cases h : z = v
    · have h4 : moveTo u v z = u := by rw [moveTo, ite_eq_left h]
      have h5 : u ∈ B i := h4 ▸ hz
      rw [h4, h]
      exact ⟨.single ⟨huv, h ▸ hz⟩, .single ⟨huv.symm, hBA i u h5⟩⟩
    · rw [moveTo, ite_eq_right h]; exact ⟨.refl, .refl⟩
  refine ⟨A, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply Whole.connected
    obtain ⟨⟨x₀, hx₀⟩⟩ := (h1 i).nonempty
    have step : ∀ x y : B i, ((mergeGraph G u v).induce (B i)).Reachable x y →
        Joined G (A i) x.1 y.1 := by
      rintro x y ⟨p⟩
      induction p with
      | nil => exact .refl
      | @cons x z y hxz _ ih =>
        refine ReflTransGen.trans ?_ ih
        obtain ⟨_, a, b, hab, ha, hb⟩ := hxz
        have ha' : moveTo u v a = x.1 := ha
        have hb' : moveTo u v b = z.1 := hb
        have hA : a ∈ A i := by change moveTo u v a ∈ B i; rw [ha']; exact x.2
        have hB : b ∈ A i := by change moveTo u v b ∈ B i; rw [hb']; exact z.2
        have h4 := (near i a hA).1
        have h5 := (near i b hB).2
        rw [ha'] at h4; rw [hb'] at h5
        exact ReflTransGen.trans (ReflTransGen.tail h4 ⟨hab, hB⟩) h5
    refine ⟨x₀, hBA i x₀ hx₀, fun z hz => ?_⟩
    exact ReflTransGen.trans (step ⟨x₀, hx₀⟩ ⟨_, hz⟩ ((h1 i).preconnected _ _)) (near i z hz).1
  · exact Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 (h2 i j hij) hz hz'
  · obtain ⟨x, hx, y, hy, _, a, b, hab, ha, hb⟩ := h3 i j hij
    exact ⟨a, by change moveTo u v a ∈ B i; rw [ha]; exact hx, b,
      by change moveTo u v b ∈ B j; rw [hb]; exact hy, hab⟩

/-- How the value at `z` changes when `v` moves to `u`. -/
def turnAt (v : V) (b : Bool) (z : V) : Bool := if z = v then b else true

/-- Merge the two ends of `f` and drop `f`. -/
def Signed.merge (D : Signed V E) (f : E) : Signed V {g // g ≠ f} where
  src g := moveTo (D.src f) (D.tgt f) (D.src g.1)
  tgt g := moveTo (D.src f) (D.tgt f) (D.tgt g.1)
  same g := (D.same g.1 == turnAt (D.tgt f) (D.same f) (D.src g.1))
    == turnAt (D.tgt f) (D.same f) (D.tgt g.1)

/-- Drop the edge `f`. -/
def Signed.drop (D : Signed V E) (f : E) : Signed V {g // g ≠ f} where
  src g := D.src g.1
  tgt g := D.tgt g.1
  same g := D.same g.1

theorem long_drop {f : E} (h : D.Long w) : (D.drop f).Long fun g => w g.1 := fun p c hc =>
  h p c (hc.map Subtype.val fun _ _ _ h => h)

theorem long_merge {f : E} (h0 : w f = 0) (h : D.Long w) :
    (D.merge f).Long fun g => w g.1 := by
  let τ : V × Bool → V × Bool := fun p =>
    (moveTo (D.src f) (D.tgt f) p.1, p.2 == turnAt (D.tgt f) (D.same f) p.1)
  have hτf : ∀ p, τ (flip p) = flip (τ p) := fun p => by
    refine Prod.ext rfl ?_
    change ((!p.2) == turnAt (D.tgt f) (D.same f) p.1) = !(p.2 == turnAt (D.tgt f) (D.same f) p.1)
    cases p.2 <;> cases turnAt (D.tgt f) (D.same f) p.1 <;> rfl
  have hstep : ∀ g p' q', (D.merge f).Step g p' q' → ∃ p q, D.Step g.1 p q ∧ τ p = p' ∧ τ q = q' := by
    rintro g ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h1, h2⟩
    simp only [Signed.merge] at h1 h2
    have bb : ∀ a b : Bool, ((a == b) == b) = a := by decide
    have bc : ∀ a s t o : Bool, ((a == ((s == t) == o)) == o) = ((a == t) == s) := by decide
    have bd : ∀ a s t o : Bool, ((a == ((s == t) == o)) == t) = ((a == o) == s) := by decide
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(D.src g.1, p2 == turnAt (D.tgt f) (D.same f) (D.src g.1)),
        (D.tgt g.1, q2 == turnAt (D.tgt f) (D.same f) (D.tgt g.1)), ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩,
        Prod.ext rfl (bb _ _), Prod.ext rfl (bb _ _)⟩
      simp only [h2]; exact bc _ _ _ _
    · refine ⟨(D.tgt g.1, p2 == turnAt (D.tgt f) (D.same f) (D.tgt g.1)),
        (D.src g.1, q2 == turnAt (D.tgt f) (D.same f) (D.src g.1)), ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩,
        Prod.ext rfl (bb _ _), Prod.ext rfl (bb _ _)⟩
      simp only [h2]; exact bd _ _ _ _
  have hsame : ∀ p q, τ p = τ q → D.Len w p q 0 := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    have h1 : moveTo (D.src f) (D.tgt f) p1 = moveTo (D.src f) (D.tgt f) q1 := congrArg Prod.fst hpq
    have h2 : (p2 == turnAt (D.tgt f) (D.same f) p1) = (q2 == turnAt (D.tgt f) (D.same f) q1) :=
      congrArg Prod.snd hpq
    have go : D.Step f (p1, p2) (q1, q2) → D.Len w (p1, p2) (q1, q2) 0 := fun hs => by
      have := Signed.Len.cons (w := w) hs (.nil _)
      rwa [h0, add_zero] at this
    have bt : ∀ a b c : Bool, (a == true) = (b == c) → b = (a == c) := by decide
    have bu : ∀ a b c : Bool, (a == c) = (b == true) → b = (a == c) := by decide
    have be : ∀ a b c : Bool, (a == c) = (b == c) → a = b := by decide
    unfold moveTo at h1
    unfold turnAt at h2
    split_ifs at h1 h2 with a b b
    · rw [a, b, be _ _ _ h2]; exact .nil _
    · exact go ⟨Or.inr ⟨a, h1.symm⟩, bu _ _ _ h2⟩
    · exact go ⟨Or.inl ⟨h1, b⟩, bt _ _ _ h2⟩
    · rw [h1, be _ _ _ h2]; exact .nil _
  have hlift : ∀ p' q' c, (D.merge f).Len (fun g => w g.1) p' q' c →
      ∀ p q, τ p = p' → τ q = q' → D.Len w p q c := by
    intro p' q' c hc
    induction hc with
    | nil => exact fun p q hp hq => hsame p q (hp.trans hq.symm)
    | cons h1 _ ih =>
      intro p q hp hq
      obtain ⟨a, b, hab, ha, hb⟩ := hstep _ _ _ h1
      have h2 := (hsame p a (hp.trans ha.symm)).trans (.cons hab (ih b q hb hq))
      rwa [zero_add] at h2
  intro p' c hc
  have hp : ∃ p, τ p = p' := by
    generalize hq : flip p' = q' at hc
    cases hc with
    | nil => have := congrArg Prod.snd hq; simp [flip] at this
    | cons h1 _ => obtain ⟨a, _, _, ha, _⟩ := hstep _ _ _ h1; exact ⟨a, ha⟩
  obtain ⟨p, rfl⟩ := hp
  exact h p c (hlift _ _ _ hc p (flip p) rfl (hτf p))

end Merge

/-- **Lengths of a signed multigraph without a `K₅` minor.** When each closed walk that returns to the
opposite value has length at least one, some distribution on the assignments misses each edge with
probability at most its length. -/
theorem covered_of_long [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (E : Type) [Fintype E]
    [DecidableEq E] (D : Signed V E) (G : SimpleGraph V) (w : E → ℚ), Fintype.card E = n →
    ¬ HasCliqueMinor G 5 → (∀ g, D.src g ≠ D.tgt g → G.Adj (D.src g) (D.tgt g)) → (∀ e, 0 ≤ w e) →
    D.Long w → Covered D.missed w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ D G w hn hG hadj h0 hlong
  have hsub : ∀ f : E, Fintype.card {g // g ≠ f} < n := fun f => by
    rw [← hn]; exact Fintype.card_subtype_lt (x := f) (by simp)
  have hdrop : ∀ (w : E → ℚ) (f : E), (∀ e, 0 ≤ w e) → D.Long w → (1 ≤ w f ∨ ∀ s, f ∉ D.missed s) →
      Covered D.missed w := by
    intro w f h0 hlong hf
    refine (ih _ (hsub f) _ (D.drop f) G (fun g => w g.1) rfl hG (fun g hg => hadj g.1 hg)
      (fun g => h0 g.1) (long_drop hlong)).carry id fun e => ?_
    by_cases he : e = f
    · subst he; right; exact hf.elim (fun h => Or.inr h) fun h => Or.inl ⟨h0 e, h⟩
    · left
      refine ⟨⟨e, he⟩, le_rfl, fun s hs => ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩
  by_cases hl : ∀ g, D.src g ≠ D.tgt g
  · by_contra hc
    have hm : Minimal D.circuits D.missed := by
      refine ⟨fun C hC s => (mem_circuits.1 hC).odd s, ?_, ?_, fun T hT hf => shape_of_full hl hT hf⟩
      · rintro w hw ⟨f, hf⟩
        refine (ih _ (hsub f) _ (D.merge f) (mergeGraph G (D.src f) (D.tgt f)) (fun g => w g.1) rfl
          (fun h => hG (minor_of_merge (hadj f (hl f)) (by omega) h))
          (fun g hg => ⟨hg, _, _, hadj g.1 (hl g.1), rfl, rfl⟩) (fun g => hw.nonneg g.1)
          (long_merge hf (long_of_feasible hl hw))).carry
          (fun x z => x (moveTo (D.src f) (D.tgt f) z) == turnAt (D.tgt f) (D.same f) z) fun e => ?_
        by_cases he : e = f
        · subst he
          right; left
          refine ⟨hw.nonneg e, fun s => ?_⟩
          rw [mem_missed, not_not]
          simp only [moveTo, turnAt, hl e, ite_true, ite_false]
          cases s (D.src e) <;> cases D.same e <;> rfl
        · left
          refine ⟨⟨e, he⟩, le_rfl, fun s hs => ?_⟩
          rw [mem_missed] at hs ⊢
          have bb : ∀ a b s t o : Bool, ((a == t) == (b == o)) ≠ s → (a == b) ≠ ((s == t) == o) := by
            decide
          exact bb _ _ _ _ _ hs
      · intro w f hw
        refine ⟨1, hdrop _ f (fun e => ?_) ?_ (Or.inl (by simp))⟩
        · by_cases he : e = f
          · subst he; simp
          · rw [Function.update_of_ne he]; exact hw.nonneg e
        · -- raising one length to at least one keeps all walks long
          refine long_of_feasible hl ⟨fun e => ?_, fun C hC => ?_⟩
          · by_cases he : e = f
            · subst he; simp
            · rw [Function.update_of_ne he]; exact hw.nonneg e
          · by_cases hfC : f ∈ C
            · refine le_trans (by simp) (Finset.single_le_sum (f := Function.update w f 1)
                (fun e _ => ?_) hfC)
              by_cases he : e = f
              · subst he; simp
              · rw [Function.update_of_ne he]; exact hw.nonneg e
            · rw [Finset.sum_congr rfl fun e he =>
                Function.update_of_ne (ne_of_mem_of_not_mem he hfC) _ _]
              exact hw.long C hC
    obtain ⟨r, e, s, C, ht⟩ := exists_triple hm (feasible_of_long h0 hlong) hc
    exact hG (minor_of_triple (fun g => hadj g (hl g)) ht)
  · push Not at hl
    obtain ⟨f, hf⟩ := hl
    refine hdrop w f h0 hlong ?_
    by_cases hs : D.same f = true
    · right; intro s
      simp [Signed.missed, hf, hs]
    · left
      have hst : D.Step f (D.src f, true) (flip (D.src f, true)) :=
        ⟨Or.inl ⟨rfl, hf⟩, by simp [flip, hs]⟩
      have := hlong _ _ (.cons hst (.nil _))
      rwa [add_zero] at this

end Induct

/-! ## 8. Balanced tables -/

section Balanced

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Table V Bool} {d : ℚ}

/-- The demands of a graph: each pair of neighbours once for equal and once for different values. -/
def demands (G : SimpleGraph V) : Signed V ({q : V × V // G.Adj q.1 q.2} × Bool) where
  src g := g.1.1.1
  tgt g := g.1.1.2
  same g := g.2

/-- The length of a demand: how often the table violates it, plus `d`. -/
def demandLength (P : Table V Bool) (d : ℚ) (g : {q : V × V // G.Adj q.1 q.2} × Bool) : ℚ :=
  miss (P g.1.1.1 g.1.1.2) g.2 + d

theorem miss_turn (hP : IsTable G P) {i j : V} (h : G.Adj i j) (b : Bool) :
    miss (P j i) b = miss (P i j) b := by
  have h1 := hP.symm i j h
  cases b <;> simp only [miss, Bool.false_eq_true, ite_true, ite_false, h1]; ring

theorem edgeLength_step (hP : IsTable G P) {g : {q : V × V // G.Adj q.1 q.2} × Bool} {p q : V × Bool}
    (h : (demands G).Step g p q) : edgeLength G P d p q = demandLength P d g := by
  obtain ⟨h1, h2⟩ := h
  have hg := g.1.2
  have h3 : (p.2 == q.2) = g.2 := by
    rw [h2]; change (p.2 == (p.2 == g.2)) = g.2; cases p.2 <;> cases g.2 <;> rfl
  have h4 : G.Adj p.1 q.1 ∧ miss (P p.1 q.1) g.2 = miss (P g.1.1.1 g.1.1.2) g.2 := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact ⟨hg, rfl⟩
    · rw [a, b]; exact ⟨hg.symm, miss_turn hP hg g.2⟩
  unfold edgeLength demandLength
  rw [ite_eq_right h4.1.ne, ite_eq_left h4.1, h3, h4.2]

/-- How often an account misses a demand. -/
theorem sum_missed [DecidableEq ({q : V × V // G.Adj q.1 q.2} × Bool)]
    [Fintype ({q : V × V // G.Adj q.1 q.2} × Bool)] (μ : (V → Bool) → ℚ)
    (g : {q : V × V // G.Adj q.1 q.2} × Bool) :
    ∑ s, μ s * chi ((demands G).missed s) g = miss (tableOf μ g.1.1.1 g.1.1.2) g.2 := by
  have h : ∀ s, μ s * chi ((demands G).missed s) g
      = if (s g.1.1.1 == s g.1.1.2) ≠ g.2 then μ s else 0 := fun s => by
    rw [chi_missed]; simp only [mul_ite, mul_one, mul_zero]; rfl
  rw [Finset.sum_congr rfl fun s _ => h s]
  cases hb : g.2 <;> simp only [miss, tableOf, Bool.false_eq_true, ite_true, ite_false] <;>
    rw [← Finset.sum_add_distrib] <;> refine Finset.sum_congr rfl fun s _ => ?_ <;>
    cases s g.1.1.1 <;> cases s g.1.1.2 <;> simp

/-- Toss a fair coin and turn all values over on heads. -/
def evenOut (μ : (V → Bool) → ℚ) : (V → Bool) → ℚ := fun x => (μ x + μ fun i => !x i) / 2

theorem tableOf_evenOut (μ : (V → Bool) → ℚ) (i j : V) (a b : Bool) :
    tableOf (evenOut μ) i j a b = (tableOf μ i j a b + tableOf μ i j (!a) (!b)) / 2 := by
  unfold tableOf evenOut
  have h : ∑ x : V → Bool, (if x i = a ∧ x j = b then μ (fun i => !x i) else 0)
      = ∑ x, if x i = !a ∧ x j = !b then μ x else 0 := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot) _ _ fun x => ?_
    have h1 : ∀ k, (Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot) x k = !x k := fun k => rfl
    rw [h1, h1]
    have h2 : ((!x i) = !a ∧ (!x j) = !b) ↔ (x i = a ∧ x j = b) := by
      cases x i <;> cases x j <;> cases a <;> cases b <;> decide
    simp only [h2]; rfl
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

theorem isAccount_evenOut {μ : (V → Bool) → ℚ} (h : IsAccount μ) : IsAccount (evenOut μ) := by
  refine ⟨fun x => div_nonneg (add_nonneg (h.nonneg _) (h.nonneg _)) (by norm_num), ?_⟩
  have h1 : ∑ x : V → Bool, μ (fun i => !x i) = ∑ x, μ x :=
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot) _ _ fun x => rfl
  unfold evenOut
  rw [← Finset.sum_div, Finset.sum_add_distrib, h1, h.total]; norm_num

/-- **Balanced tables on a graph without a `K₅` minor.** When every cycle is within `d`, some account
is within `d` on every edge. -/
theorem balanced_within_of_no_five (hG : ¬ HasCliqueMinor G 5) (hP : IsTable G P)
    (hB : Balanced G P) (hd : 0 ≤ d) (hcyc : CyclesWithin G P d) :
    ∃ μ, IsAccount μ ∧ tableDist G P (tableOf μ) ≤ d := by
  classical
  have hlong : (demands G).Long (demandLength P d) := long_of_walks fun m x g hw hx => by
    refine (edgeLength_odd hP hd hcyc m x hx).trans_eq ?_
    exact Finset.sum_congr rfl fun k hk => edgeLength_step hP (hw k (Finset.mem_range.1 hk))
  obtain ⟨μ, h0, h1, h2⟩ := covered_of_long _ _ (demands G) G (demandLength P d) rfl hG
    (fun g _ => g.1.2)
    (fun g => add_nonneg (miss_nonneg (hP.nonneg _ _ g.1.2) _) hd) hlong
  have hμ : IsAccount μ := ⟨h0, h1⟩
  refine ⟨evenOut μ, isAccount_evenOut hμ, tableDist_le_iff.2 ⟨hd, fun i j h => ?_⟩⟩
  have hT := tableOf_total μ i j
  rw [hμ.total] at hT
  have e1 : P i j = pairTable (1 / 2) (1 / 2) (miss (P i j) true) := by
    have h3 : ∑ a, P i j a true = 1 / 2 := by
      rw [← hB j i h.symm true]
      exact Finset.sum_congr rfl fun a _ => (hP.symm i j h a true).symm
    have h4 := eq_pairTable (hP.total i j h)
    rwa [hB i j h true, h3] at h4
  have e2 : tableOf (evenOut μ) i j = pairTable (1 / 2) (1 / 2) (miss (tableOf μ i j) true) := by
    simp only [Fintype.sum_bool] at hT
    funext a b
    rw [tableOf_evenOut]
    cases a <;> cases b <;> simp [pairTable, miss] <;> linarith
  have h3 := h2 (⟨(i, j), h⟩, true)
  have h4 := h2 (⟨(i, j), h⟩, false)
  rw [sum_missed] at h3 h4
  simp only [demandLength] at h3 h4
  have h5 := miss_add (hP.total i j h)
  have h6 := miss_add hT
  rw [e1, e2, tv_pairTable, abs_le]
  constructor <;> linarith

/-- **On a graph without a `K₅` minor the distance of a balanced table is the largest cycle
distance.** -/
theorem balanced_distance_of_no_five (hG : ¬ HasCliqueMinor G 5) (hP : IsTable G P)
    (hB : Balanced G P) (d : ℚ) :
    IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d := by
  obtain ⟨e, he⟩ := exists_greatest_cycleDistance hP hB.consistent
  have he0 : 0 ≤ e := he.2 (Or.inl rfl)
  have h1 : IsDistance G P e := by
    obtain ⟨μ, hμ, hle⟩ := balanced_within_of_no_five hG hP hB he0
      ((cyclesWithin_iff hP hB.consistent he0).2 fun r hr => he.2 (Or.inr hr))
    refine isDistance_of hμ hle fun ν hν => ?_
    rcases he.1 with h | h
    · rw [Set.mem_singleton_iff.1 h]; exact tableDist_nonneg _ _ _
    · exact cycleDistance_le_account h hν
  exact ⟨fun h => by rw [h.unique h1]; exact he, fun h => by rw [h.unique he]; exact h1⟩

/-- Every graph with a `K₅` minor has a balanced table with all cycles at zero and no account. -/
theorem balanced_counterexample (hG : HasCliqueMinor G 5) :
    ∃ P : Table V Bool, IsTable G P ∧ Balanced G P ∧ (∀ r, IsCycleDistance G P r → r = 0) ∧
      ¬ IsDistance G P 0 := by
  obtain ⟨p, h1, h2⟩ := carry_minor (by norm_num) five_fits hG
  refine ⟨tableFrom (1 / 2) p, isTable_tableFrom G h1, fun i j _ a => ?_,
    fun r => cycleDistance_tableFrom G h1, fun h => ?_⟩
  · rw [tableFrom_margin]; cases a <;> norm_num
  · have := (h2 h).unique five_distance
    norm_num at this

/-- **The graphs on which the cycles decide the distance of every balanced table are those without a
`K₅` minor.** -/
theorem cycles_give_balanced_distance_iff (G : SimpleGraph V) :
    (∀ P : Table V Bool, IsTable G P → Balanced G P → ∀ d,
      (IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d))
      ↔ ¬ HasCliqueMinor G 5 := by
  refine ⟨fun h hG => ?_, fun hG P hP hB d => balanced_distance_of_no_five hG hP hB d⟩
  obtain ⟨P, hP, hB, h1, h2⟩ := balanced_counterexample hG
  exact h2 ((h P hP hB 0).2 ⟨Or.inl rfl, fun r hr => hr.elim (fun h => h.le) fun h => (h1 r h).le⟩)

/-- The same graphs are those on which zero on every cycle gives zero. -/
theorem balanced_zero_on_cycles_iff (G : SimpleGraph V) :
    (∀ P : Table V Bool, IsTable G P → Balanced G P → (∀ r, IsCycleDistance G P r → r = 0) →
      IsDistance G P 0) ↔ ¬ HasCliqueMinor G 5 := by
  refine ⟨fun h hG => ?_, fun hG P hP hB h => ?_⟩
  · obtain ⟨P, hP, hB, h1, h2⟩ := balanced_counterexample hG
    exact h2 (h P hP hB h1)
  · exact (balanced_distance_of_no_five hG hP hB 0).2
      ⟨Or.inl rfl, fun r hr => hr.elim (fun h => h.le) fun h' => (h r h').le⟩

end Balanced

end CommonAccount

#print axioms CommonAccount.covered_of_long
#print axioms CommonAccount.minor_of_triple
#print axioms CommonAccount.balanced_within_of_no_five
#print axioms CommonAccount.balanced_distance_of_no_five
#print axioms CommonAccount.balanced_counterexample
#print axioms CommonAccount.cycles_give_balanced_distance_iff
#print axioms CommonAccount.balanced_zero_on_cycles_iff
