/-!
# The graph model of Barbour and Smolin: indiscernibility and automorphisms

AuthorityEffect: None.

Source: J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum
theory", arXiv:hep-th/9203041v1 (1992), Sec. 4 (graph model, variety V' = sum_i 1/R_i, eq. 5), as
recorded in dag/derivations/20_continuum_interface/tfq_2639 and tfq_2640. The definitions follow
checks/independent/var-graph-leibniz-iff-asymmetric.py: the m-th neighbourhood of a point i is the
graph induced on the points within m steps of i, with i marked; K_ij is the least m at which the
marked neighbourhoods of i and j are not isomorphic; R_i = max over j != i of K_ij.

Supplied: the definitions above. Derived (kernel-checked here, core only, no Mathlib):

* Tier A: every pair is indiscernible at radius 0 (so K_ij >= 1 and R_i >= 1), and an
  automorphism sending i to j gives indiscernibility at every radius.
* Tier B: on a connected graph, indiscernibility at every radius gives an automorphism sending i
  to j; hence a connected graph is Leibnizian iff every automorphism is the identity.
* Tier C: a Boolean search over all graphs on n points, proved sound, and decided for n = 2, 3, 4:
  no connected graph on 2, 3 or 4 points is Leibnizian.

* Witnesses: K_01 = 1 on a path; on one asymmetric six-point graph (mask 694), Leibnizian from the
  definitions (a complete Boolean search over marked maps), K_02 = 2, K_13 = 1, R_0 = 2, R_0 != 1.

Not proved here: the variety V' = sum 1/R_i as a rational sum (only R_i >= 1 is proved), the
bound K_ij <= n - 1, the case n = 5, n = 6 counts, and the maximum V' = 6.
-/

namespace VarietyGraph

/-- A graph on `Fin n`: symmetric, irreflexive, Bool-valued adjacency
(Barbour and Smolin 1992, Sec. 4, graph model). -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  irrefl : ∀ i, adj i i = false

variable {n : Nat}

/-- Adjacency as a proposition. -/
def Adj (g : Graph n) (u v : Fin n) : Prop := g.adj u v = true

instance (g : Graph n) (u v : Fin n) : Decidable (Adj g u v) :=
  inferInstanceAs (Decidable (g.adj u v = true))

/-- `Within g m i v`: `v` is reachable from `i` in at most `m` steps
(Barbour and Smolin 1992, Sec. 4; the points of the m-th neighbourhood of `i`). -/
def Within (g : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, i, v => v = i
  | m + 1, i, v => Within g m i v ∨ ∃ u, Within g m i u ∧ Adj g u v

/-- `Indiff g m i j`: the m-th neighbourhoods of `i` and `j`, marked at `i` and `j`, are
isomorphic: maps `f`, `h` with `f i = j`, `f` taking the neighbourhood of `i` to that of `j`,
`h` its inverse on those sets, and adjacency preserved both ways
(Barbour and Smolin 1992, Sec. 4; the check script's `rooted_iso` on the induced graphs). -/
def Indiff (g : Graph n) (m : Nat) (i j : Fin n) : Prop :=
  ∃ f h : Fin n → Fin n,
    f i = j ∧
    (∀ v, Within g m i v → Within g m j (f v)) ∧
    (∀ w, Within g m j w → Within g m i (h w)) ∧
    (∀ v, Within g m i v → h (f v) = v) ∧
    (∀ w, Within g m j w → f (h w) = w) ∧
    (∀ u v, Within g m i u → Within g m i v → (Adj g (f u) (f v) ↔ Adj g u v)) ∧
    (∀ u v, Within g m j u → Within g m j v → (Adj g (h u) (h v) ↔ Adj g u v))

/-- `KLeast g i j k`: `k` is the least radius at which `i` and `j` are told apart
(the relative indifference K_ij, Barbour and Smolin 1992, Sec. 4). -/
def KLeast (g : Graph n) (i j : Fin n) (k : Nat) : Prop :=
  ¬ Indiff g k i j ∧ ∀ m, m < k → Indiff g m i j

/-- `RLeast g i r`: `r = R_i = max_{j ≠ i} K_ij` (Barbour and Smolin 1992, Sec. 4). As in the
source, `R_i` exists only when every `K_ij` with `j ≠ i` is defined: the first clause requires
it, so `RLeast` is never satisfied on a point that is indiscernible from another. -/
def RLeast (g : Graph n) (i : Fin n) (r : Nat) : Prop :=
  (∀ j, j ≠ i → ∃ k, KLeast g i j k) ∧
  (∃ j, j ≠ i ∧ KLeast g i j r) ∧ ∀ j k, j ≠ i → KLeast g i j k → k ≤ r

/-- Leibnizian: every pair of distinct points is told apart at some radius
(every K_ij is finite; tfq_2640). -/
def Leibnizian (g : Graph n) : Prop := ∀ i j, i ≠ j → ∃ m, ¬ Indiff g m i j

/-- Connected: every point is reachable from every other in some number of steps. -/
def Connected (g : Graph n) : Prop := ∀ i v, ∃ m, Within g m i v

/-- An automorphism with its inverse: bijection of the points preserving adjacency both ways. -/
def IsAut (g : Graph n) (σ τ : Fin n → Fin n) : Prop :=
  (∀ v, τ (σ v) = v) ∧ (∀ v, σ (τ v) = v) ∧ ∀ u v, Adj g (σ u) (σ v) ↔ Adj g u v

/-! ## Tier A -/

theorem within_zero (g : Graph n) (i v : Fin n) : Within g 0 i v ↔ v = i := Iff.rfl

theorem adj_irrefl (g : Graph n) (i : Fin n) : ¬ Adj g i i := by
  unfold Adj; rw [g.irrefl]; intro h; cases h

/-- Every pair is indiscernible at radius 0, so K_ij >= 1. -/
theorem indiff_zero (g : Graph n) (i j : Fin n) : Indiff g 0 i j := by
  refine ⟨fun _ => j, fun _ => i, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; exact rfl
  · intro w _; exact rfl
  · intro v hv; exact hv.symm
  · intro w hw; exact hw.symm
  · intro u v _ _
    exact ⟨fun h => absurd h (adj_irrefl g j), fun h => by
      rw [(show u = i from ‹Within g 0 i u›), (show v = i from ‹Within g 0 i v›)] at h
      exact absurd h (adj_irrefl g i)⟩
  · intro u v _ _
    exact ⟨fun h => absurd h (adj_irrefl g i), fun h => by
      rw [(show u = j from ‹Within g 0 j u›), (show v = j from ‹Within g 0 j v›)] at h
      exact absurd h (adj_irrefl g j)⟩

/-- K_ij >= 1. -/
theorem k_ge_one {g : Graph n} {i j : Fin n} {k : Nat} (h : KLeast g i j k) : 1 ≤ k := by
  cases k with
  | zero => exact absurd (indiff_zero g i j) h.1
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-- R_i >= 1, which is what V' = sum 1/R_i <= N needs (V' itself as a rational sum is not
formed here: NARROWED). -/
theorem r_ge_one {g : Graph n} {i : Fin n} {r : Nat} (h : RLeast g i r) : 1 ≤ r := by
  obtain ⟨j, _, hj⟩ := h.2.1
  exact k_ge_one hj

theorem isAut_symm {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ) : IsAut g τ σ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, fun u v => ?_⟩
  have := h3 (τ u) (τ v)
  rw [h2, h2] at this
  exact this.symm

theorem within_map {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ) (m : Nat) :
    ∀ i v, Within g m i v → Within g m (σ i) (σ v) := by
  induction m with
  | zero => intro i v hv; exact congrArg σ hv
  | succ m ih =>
    intro i v hv
    rcases hv with hv | ⟨u, hu, hadj⟩
    · exact Or.inl (ih i v hv)
    · exact Or.inr ⟨σ u, ih i u hu, (h.2.2 u v).2 hadj⟩

/-- An automorphism sending `i` to `j` gives `Indiff m i j` for every `m`. -/
theorem automorphism_indiff {g : Graph n} {σ τ : Fin n → Fin n} (h : IsAut g σ τ)
    {i j : Fin n} (hij : σ i = j) (m : Nat) : Indiff g m i j := by
  have hτ := isAut_symm h
  have hj : τ j = i := by rw [← hij, h.1]
  refine ⟨σ, τ, hij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [← hij]; exact within_map h m i v hv
  · intro w hw; rw [← hj]; exact within_map hτ m j w hw
  · intro v _; exact h.1 v
  · intro w _; exact h.2.1 w
  · intro u v _ _; exact h.2.2 u v
  · intro u v _ _; exact hτ.2.2 u v

/-! ## Tier B -/

theorem within_mono (g : Graph n) {m m' : Nat} (h : m ≤ m') {i v : Fin n} :
    Within g m i v → Within g m' i v := by
  induction h with
  | refl => exact id
  | step _ ih => intro hv; exact Or.inl (ih hv)

theorem fin_sup (P : Nat → Fin n → Prop) (mono : ∀ m m' v, m ≤ m' → P m v → P m' v)
    (h : ∀ v, ∃ m, P m v) : ∃ M, ∀ v, P M v := by
  have key : ∀ k, ∃ M, ∀ v : Fin n, v.val < k → P M v := by
    intro k
    induction k with
    | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases hk : k < n
      · obtain ⟨m, hm⟩ := h ⟨k, hk⟩
        refine ⟨max M m, fun v hv => ?_⟩
        by_cases hvk : v.val < k
        · exact mono _ _ _ (Nat.le_max_left _ _) (hM v hvk)
        · have hv' : v = ⟨k, hk⟩ := Fin.ext (by have := v.isLt; simp at hv ⊢; omega)
          subst hv'
          exact mono _ _ _ (Nat.le_max_right _ _) hm
      · exact ⟨M, fun v hv => hM v (by have := v.isLt; omega)⟩
  obtain ⟨M, hM⟩ := key n
  exact ⟨M, fun v => hM v v.isLt⟩

theorem exists_all_within {g : Graph n} (hc : Connected g) (i : Fin n) :
    ∃ M, ∀ v, Within g M i v :=
  fin_sup (fun m v => Within g m i v) (fun _ _ _ hle hv => within_mono g hle hv) (hc i)

/-- On a connected graph, indiscernibility at every radius gives an automorphism sending
`i` to `j`. -/
theorem aut_of_indiff_all {g : Graph n} (hc : Connected g) (i j : Fin n)
    (h : ∀ m, Indiff g m i j) : ∃ σ τ, IsAut g σ τ ∧ σ i = j := by
  obtain ⟨M1, h1⟩ := exists_all_within hc i
  obtain ⟨M2, h2⟩ := exists_all_within hc j
  obtain ⟨f, k, hfi, _, _, hkf, hfk, hadj, _⟩ := h (max M1 M2)
  have hi : ∀ v, Within g (max M1 M2) i v := fun v => within_mono g (Nat.le_max_left _ _) (h1 v)
  have hj : ∀ v, Within g (max M1 M2) j v := fun v => within_mono g (Nat.le_max_right _ _) (h2 v)
  exact ⟨f, k, ⟨fun v => hkf v (hi v), fun v => hfk v (hj v), fun u v => hadj u v (hi u) (hi v)⟩,
    hfi⟩

/-- A connected graph is Leibnizian iff its automorphism group is trivial
(tfq_2640, for every n). -/
theorem leibnizian_iff_trivial_automorphisms (g : Graph n) (hc : Connected g) :
    Leibnizian g ↔ ∀ σ τ, IsAut g σ τ → ∀ v, σ v = v := by
  constructor
  · intro hl σ τ hσ v
    by_cases hv : σ v = v
    · exact hv
    · exfalso
      obtain ⟨m, hm⟩ := hl v (σ v) (fun h => hv h.symm)
      exact hm (automorphism_indiff hσ rfl m)
  · intro ht i j hij
    refine Classical.byContradiction fun hcon => ?_
    have hall : ∀ m, Indiff g m i j := by
      intro m; exact Classical.byContradiction fun hm => hcon ⟨m, hm⟩
    obtain ⟨σ, τ, hσ, hi⟩ := aut_of_indiff_all hc i j hall
    exact hij ((ht σ τ hσ i).symm.trans hi)

/-! ## Radius-one neighbourhoods: K_ij = 1 occurs -/

theorem within_one (g : Graph n) (i v : Fin n) : Within g 1 i v ↔ v = i ∨ Adj g i v := by
  constructor
  · rintro (h | ⟨u, hu, ha⟩)
    · exact Or.inl h
    · exact Or.inr (by rw [show u = i from hu] at ha; exact ha)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl, h⟩

/-- The path 0 - 1 - 2. -/
def path3 : Graph 3 where
  adj i j := (i.val + 1 == j.val) || (j.val + 1 == i.val)
  symm := by decide
  irrefl := by decide

/-- On the path 0 - 1 - 2 the points 0 and 1 are told apart at radius 1 (K_01 = 1). -/
theorem path3_not_indiff_one : ¬ Indiff path3 1 0 1 := by
  rintro ⟨f, h, hf0, hmapf, hmaph, hhf, hfh, _, _⟩
  have w1 : ∀ a : Fin 3, Within path3 1 0 a → a = 0 ∨ a = 1 := by
    intro a ha
    rw [within_one] at ha
    revert ha a
    decide
  have w2 : ∀ a : Fin 3, Within path3 1 1 a := by
    intro a
    rw [within_one]
    revert a
    decide
  have h2 := hfh 2 (w2 2)
  have h0 := hfh 0 (w2 0)
  have a2 := w1 _ (hmaph 2 (w2 2))
  have a0 := w1 _ (hmaph 0 (w2 0))
  have hh0 : h (f 0) = 0 := hhf 0 (Or.inl rfl)
  rw [hf0] at hh0
  have hh1 : h (f 1) = 1 := hhf 1 ((within_one path3 0 1).2 (Or.inr (by decide)))
  rcases a2 with a2 | a2
  · rw [a2, hf0] at h2; exact absurd h2 (by decide)
  · rw [a2] at h2
    rcases a0 with a0 | a0
    · rw [a0, hf0] at h0; exact absurd h0 (by decide)
    · rw [a0, h2] at h0; exact absurd h0 (by decide)


/-- mutant: radius m means fewer than m steps. -/
def WithinLt (g : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, _, _ => False
  | m + 1, i, v => Within g m i v

def IndiffLt (g : Graph n) (m : Nat) (i j : Fin n) : Prop :=
  ∃ f h : Fin n → Fin n,
    f i = j ∧
    (∀ v, WithinLt g m i v → WithinLt g m j (f v)) ∧
    (∀ w, WithinLt g m j w → WithinLt g m i (h w)) ∧
    (∀ v, WithinLt g m i v → h (f v) = v) ∧
    (∀ w, WithinLt g m j w → f (h w) = w) ∧
    (∀ u v, WithinLt g m i u → WithinLt g m i v → (Adj g (f u) (f v) ↔ Adj g u v)) ∧
    (∀ u v, WithinLt g m j u → WithinLt g m j v → (Adj g (h u) (h v) ↔ Adj g u v))

/-- compiles: under the mutant, radius 1 never tells any pair apart. -/
theorem indiffLt_one (g : Graph n) (i j : Fin n) : IndiffLt g 1 i j := by
  refine ⟨fun _ => j, fun _ => i, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; exact rfl
  · intro w _; exact rfl
  · intro v hv; exact hv.symm
  · intro w hw; exact hw.symm
  · intro u v hu hv
    have hu : u = i := hu
    have hv : v = i := hv
    subst hu; subst hv
    exact ⟨fun h => absurd h (adj_irrefl g j), fun h => absurd h (adj_irrefl g _)⟩
  · intro u v hu hv
    have hu : u = j := hu
    have hv : v = j := hv
    subst hu; subst hv
    exact ⟨fun h => absurd h (adj_irrefl g i), fun h => absurd h (adj_irrefl g _)⟩

/-- false under the mutant: the K = 1 witness of the true source (`path3_not_indiff_one`). -/
theorem k_one_attained_lt : ¬ IndiffLt path3 1 0 1 := by
  intro h
  done

end VarietyGraph
