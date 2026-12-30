import Gln.ForMathlib.Combinatorics.CreationAnnihilationOperators
later_mathlib

open Finset Real
open Fintype (card)

namespace Fermion

structure CrossingDecomposition (W : Type) [DecidableEq W] : Type 1 where
  Alphabet : Type
  ι : Type
  Bond : ι → Bool → Type
  [fintypeAlphabet : Fintype Alphabet]
  [decEqAlphabet : DecidableEq Alphabet]
  [nonemptyAlphabet : Nonempty Alphabet]
  [fintypeι : Fintype ι]
  [fintypeBond : ∀ i s, Fintype (Bond i s)]
  term : ι → (Bool → Alphabet) → W → W → ℤ
  sum_term (h x y) : ∑ i, term i h x y = if h false = h true ∧ x = y then 1 else 0
  exists_term_eq (i s) : ∃ enter leave : Bond i s → Alphabet → W → ℤ,
    ∀ h x y, term i h x y = ∑ b, enter b (h s) y * leave b (h !s) x

attribute [instance] CrossingDecomposition.fintypeAlphabet CrossingDecomposition.decEqAlphabet
  CrossingDecomposition.nonemptyAlphabet CrossingDecomposition.fintypeι
    CrossingDecomposition.fintypeBond

variable {M N m : ℕ} {X : Type} [Fintype X] [DecidableEq X]

noncomputable def levelTerm (K : ℕ) (h : Bool → lowEnergyStates M N X m) (x y : Fin N → X) : ℤ :=
  ∑ j : Fin N → Fin (2 * M) with ∑ i, (j i : ℕ) = K,
    ∏ i, (annihilateLetter M (x i) * createDifference (j i) (y i)) ((h true).1 i) ((h false).1 i)

theorem sum_levelTerm (low : m < M) {D : ℕ} (hD : N * (2 * M) < D)
    (h : Bool → lowEnergyStates M N X m) (x y : Fin N → X) :
    ∑ K ∈ range D, levelTerm K h x y = if h false = h true ∧ x = y then 1 else 0 := by
  have cheap (s i μ) : modeEnergy μ.1 ((h s).1 i μ) < M :=
    calc modeEnergy μ.1 ((h s).1 i μ) ≤ ∑ μ, modeEnergy μ.1 ((h s).1 i μ) :=
        single_le_sum_of_canonicallyOrdered (f := fun μ : _ × X => modeEnergy μ.1 _) (mem_univ μ)
      _ ≤ energy (h s).1 :=
        single_le_sum_of_canonicallyOrdered (f := fun i => ∑ μ, modeEnergy μ.1 ((h s).1 i μ))
          (mem_univ i)
      _ < M := (mem_filter.1 (h s).2).2.trans_lt low
  have level_lt (j : Fin N → Fin (2 * M)) : ∑ i, (j i : ℕ) ∈ range D := by
    grw [mem_range, Fin.is_le']
    simpa
  calc ∑ K ∈ range D, levelTerm K h x y
      = ∏ i, ∑ j : Fin (2 * M),
          (annihilateLetter M (x i) * createDifference j (y i)) ((h true).1 i) ((h false).1 i) := by
        rw [Fintype.prod_sum]
        exact sum_fiberwise_of_maps_to (fun j _ => level_lt j) _
    _ = ∏ i, if (h false).1 i = (h true).1 i ∧ x i = y i then 1 else 0 :=
        prod_congr rfl fun i
          _ => sum_annihilateLetter_mul_createDifference (cheap true i) (cheap false i) (x i) (y i)
    _ = if h false = h true ∧ x = y then 1 else 0 := by
        simp only [Fintype.prod_boole, forall_and, funext_iff, Subtype.ext_iff]

variable (M N m X) in
def bond (K : ℕ) : Bool → Finset (Fin N → State M X)
  | false => {g | energy g + N * M ≤ m + K + N}
  | true => {g | energy g + K ≤ m + N * M}

theorem exists_levelTerm_eq_sum_bond (K : ℕ) (s : Bool) : ∃ enter leave :
    bond M N m X K s → lowEnergyStates M N X m → _ → ℤ,
    ∀ h x y, levelTerm K h x y = ∑ b, enter b (h s) y * leave b (h !s) x := by
  let put (j y) (g h : State M X) := cond s (createDifference j y h g) (createDifference j y g h)
  let take (x) (g h : State M X) := cond s ((-annihilateLetter M x) g h) (annihilateLetter M x h g)
  have factor (j x y) (h : Bool → State M X) :
      (annihilateLetter M x * createDifference j y) (h true) (h false) = ∑ g,
        put j y g (h s) * take x g (h !s) := by
    cases s
    · simp [put, take, Matrix.mul_apply, mul_comm]
    · exact annihilateLetter_mul_createDifference x y j ▸ Matrix.mul_apply
  let enter (g h : Fin N → State M X) (y : Fin N → X) :=
    ∑ j : Fin N → Fin (2 * M) with ∑ i, (j i : ℕ) = K, ∏ i, put (j i) (y i) (g i) (h i)
  let leave (g h : Fin N → State M X) (x : Fin N → X) := ∏ i, take (x i) (g i) (h i)
  have expand (h : Bool → lowEnergyStates M N X m) (x y) :
      levelTerm K h x y = ∑ g, enter g (h s) y * leave g (h !s).1 x := by
    have position (j i) := factor j (x i) (y i) fun s => (h s).1 i
    simp only [levelTerm, position, Fintype.prod_sum, prod_mul_distrib, enter, sum_mul]
    exact sum_comm
  have mem {g y} (h : lowEnergyStates M N X m) (ne : enter g h y ≠ 0) : g ∈ bond M N m X K s := by
    obtain ⟨j, level, product⟩ := exists_ne_zero_of_sum_ne_zero ne
    have steps (i) : put (j i) (y i) (g i) (h.1 i) ≠ 0 := prod_ne_zero_iff.1 product i (mem_univ i)
    obtain rfl : ∑ i, (j i : ℕ) = K := (mem_filter.1 level).2
    have low : energy h.1 ≤ m := (mem_filter.1 h.2).2
    cases s
    · exact (mem_filter_univ g).2
        ((energy_mem_Icc_of_createDifference_ne_zero steps).2.trans (by gcongr))
    · exact (mem_filter_univ g).2
        ((energy_mem_Icc_of_createDifference_ne_zero steps).1.trans (by gcongr))
  refine ⟨(enter · ·), (leave · ·), fun h x y => ?_⟩
  rw [expand, sum_coe_sort _ fun g => enter g (h s) y * leave g (h !s).1 x]
  exact (sum_subset (subset_univ _) fun g _ far => by simp [of_not_not (mt (mem _) far)]).symm

variable (X) in
theorem eventually_exists_crossingDecomposition {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) (C : ℝ) :
    ∀ᶠ n in .atTop, ∃ S : CrossingDecomposition (Fin n → X),
      log (card S.Alphabet) ≤ 12 * card X * n / β ∧ C * log (card S.ι) ≤ β * n ∧
        ∀ i, S.term i ≠ 0 → ∑ s, log (card (S.Bond i s)) ≤ 2 * log (card S.Alphabet) + β * n := by
  filter_upwards [eventually_mul_log_add_le_mul (C * 4) 0 hβ.1,
    (Filter.eventually_gt_atTop (12 * card X / β / β)).natCast_atTop] with N names long
  let M := N * N
  obtain ⟨m, ⟨lower, upper⟩, largest⟩ := exists_log_card_lowEnergyStates_le M N X hβ
  have low : (m : ℝ) < N * N :=
    calc (m : ℝ) ≤ 12 * card X / β / β * N := by
          grw [(le_div_iff₀' hβ.1).2 (lower.trans upper)]
          exact le_of_eq (by ring)
      _ < N * N := mul_lt_mul_of_pos_right long (long.trans_le' (by positivity [hβ.1]))
  have bond_le {K s} (u v : ℕ) (ne : levelTerm (M := M) (N := N) (m := m) (X := X) K ≠ 0)
      (mem : ∀ g, g ∈ bond M N m X K s ↔ energy g + v ≤ u) :
      log #(bond M N m X K s) ≤ log #(lowEnergyStates M N X m) + β * (u - v - m) := by
    obtain ⟨g, hg⟩ : (bond M N m X K s).Nonempty := by
      obtain ⟨_, _, eq⟩ := exists_levelTerm_eq_sum_bond (M := M) (N := N) (m := m) (X := X) K s
      by_contra! empty
      exact ne (by simp [funext_iff, eq, attach_eq_empty_iff.2 empty])
    have le : v ≤ u := le_add_self.trans ((mem g).1 hg)
    have bond_eq : bond M N m X K s = lowEnergyStates M N X (u - v) := by
      simp [Finset.ext_iff, mem, Nat.le_sub_iff_add_le le]
    have slope : log #(bond M N m X K s) - β * (u - v) ≤
        log #(lowEnergyStates M N X m) - β * m := by
      simpa only [bond_eq, Nat.cast_sub le] using largest (u - v)
    linarith
  have bonds (K) (ne : levelTerm (M := M) (N := N) (m := m) (X := X) K ≠ 0) :
      log #(bond M N m X K true) + log #(bond M N m X K false) ≤
        2 * log #(lowEnergyStates M N X m) + β * N := by
    have first : log #(bond M N m X K false) ≤ log #(lowEnergyStates M N X m) + β * (m + K + N - N * M - m) :=
      mod_cast bond_le (s := false) (m + K + N) (N * M) ne (mem_filter_univ ·)
    have last : log #(bond M N m X K true) ≤ log #(lowEnergyStates M N X m) +
        β * (m + N * M - K - m) :=
      mod_cast bond_le (s := true) (m + N * M) K ne (mem_filter_univ ·)
    linarith
  have size : N * (2 * (N * N)) < (N + 1) ^ 4 := by clear * -; ring_nf; omega
  let S : CrossingDecomposition (Fin N → X) := {
    Alphabet := lowEnergyStates M N X m
    ι := Fin ((N + 1) ^ 4)
    Bond K s := bond M N m X K s
    nonemptyAlphabet := (lowEnergyStates_nonempty m).to_subtype
    term K := levelTerm K
    sum_term h x y :=
      (sum_range (levelTerm · h x y)).symm.trans (sum_levelTerm (mod_cast low) size ..)
    exists_term_eq K := exists_levelTerm_eq_sum_bond K }
  refine ⟨S, ?_, ?_, fun K ne => ?_⟩
  · simpa only [S, Fintype.card_coe] using upper
  · simpa [S, mul_assoc] using names
  · simpa only [S, Fintype.sum_bool, Fintype.card_coe] using bonds K ne

end Fermion
