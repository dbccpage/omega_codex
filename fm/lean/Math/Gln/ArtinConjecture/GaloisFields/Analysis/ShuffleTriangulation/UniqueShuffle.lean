import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.ShuffleIndices

set_option autoImplicit false
open Finset

noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.z6tri

def valid (q q' : ℕ) (V : ℕ → ℝ) (A : Finset ℕ) : Prop := IsAntitoneInUnitInterval (q + q') (fun m => V (shuffleIndex q A m))

theorem uniq_half {q q' : ℕ} {A A' : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (hA' : A' ∈ powersetCard q (range (q + q'))) {V : ℕ → ℝ} (hg : Gen q q' V)
    (h : valid q q' V A) (h' : valid q q' V A') {m : ℕ} (hmn : m < q + q')
    (hmA : m ∈ A) (hmA' : m ∉ A') (hbelow : ∀ l < m, (l ∈ A ↔ l ∈ A')) : False := by
  have hc : cA A m = cA A' m := by
    unfold cA; congr 1; ext x; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hbelow x h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hbelow x h2).2 h1, h2⟩
  have hb : bC A m = bC A' m := by
    have := cA_add_bC_eq_self A m; have := cA_add_bC_eq_self A' m; omega
  have hi : cA A m < q := cA_lt_left_of_mem hA hmA
  have hj : bC A' m < q' := bC_lt_right_of_notMem hA' hmA' hmn
  obtain ⟨l, hln, hl⟩ := shuffleIndex_surj hA (k := q + bC A m) (by omega)
  have hlA : l ∉ A := fun hh => by have := (mem_iff_shuffleIndex_lt hA hln).1 hh; omega
  have hlb : bC A l = bC A m := by unfold shuffleIndex at hl; rw [if_neg hlA] at hl; omega
  have hml : m < l := by
    rcases lt_trichotomy l m with h1 | h1 | h1
    · have := bC_lt_bC_of_notMem hlA h1; omega
    · exact absurd (h1 ▸ hmA) hlA
    · exact h1
  have e1 := h.1 m l hml.le hln
  simp only at e1
  rw [hl, show shuffleIndex q A m = cA A m from if_pos hmA] at e1
  obtain ⟨l', hln', hl'⟩ := shuffleIndex_surj hA' (k := cA A m) (by omega)
  have hlA' : l' ∈ A' := (mem_iff_shuffleIndex_lt hA' hln').2 (by omega)
  have hlc : cA A' l' = cA A' m := by unfold shuffleIndex at hl'; rw [if_pos hlA'] at hl'; omega
  have hml' : m < l' := by
    rcases lt_trichotomy l' m with h1 | h1 | h1
    · have := cA_lt_cA_of_mem hlA' h1; omega
    · exact absurd (h1 ▸ hlA') hmA'
    · exact h1
  have e2 := h'.1 m l' hml'.le hln'
  simp only at e2
  rw [hl', show shuffleIndex q A' m = q + bC A' m from if_neg hmA', ← hb] at e2
  exact hg _ hi _ (by omega) (le_antisymm e2 e1)

theorem uniq {q q' : ℕ} {A A' : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (hA' : A' ∈ powersetCard q (range (q + q'))) {V : ℕ → ℝ} (hg : Gen q q' V)
    (h : valid q q' V A) (h' : valid q q' V A') : A = A' := by
  by_contra hne
  have hex : ∃ m, ¬ (m ∈ A ↔ m ∈ A') := by
    by_contra hc; push Not at hc; exact hne (Finset.ext hc)
  classical
  let m := Nat.find hex
  have hm : ¬ (m ∈ A ↔ m ∈ A') := Nat.find_spec hex
  have hbelow : ∀ l < m, (l ∈ A ↔ l ∈ A') := fun l hl => by
    have := Nat.find_min hex hl; push Not at this; tauto
  have hsub : ∀ {B : Finset ℕ}, B ∈ powersetCard q (range (q + q')) → m ∈ B → m < q + q' :=
    fun hB hmB => mem_range.1 ((mem_powersetCard.1 hB).1 hmB)
  by_cases hmA : m ∈ A
  · have hmA' : m ∉ A' := fun hh => hm ⟨fun _ => hh, fun _ => hmA⟩
    exact uniq_half hA hA' hg h h' (hsub hA hmA) hmA hmA' hbelow
  · have hmA' : m ∈ A' := by tauto
    exact uniq_half hA' hA hg h' h (hsub hA' hmA') hmA' hmA fun l hl => (hbelow l hl).symm

def LargerSecondBlockCount (q q' : ℕ) (V : ℕ → ℝ) (i : ℕ) : ℕ := ((range q').filter (fun j => V i < V (q + j))).card
def aS (q q' : ℕ) (V : ℕ → ℝ) (i : ℕ) : ℕ := i + LargerSecondBlockCount q q' V i
def Ast (q q' : ℕ) (V : ℕ → ℝ) : Finset ℕ := (range q).image (aS q q' V)

section ex
variable {q q' : ℕ} {V : ℕ → ℝ} (hW : IsOrderedOnBothBlocks q q' V)
include hW

theorem aS_lt {i i' : ℕ} (hii' : i < i') (hi' : i' < q) : aS q q' V i < aS q q' V i' := by
  have : LargerSecondBlockCount q q' V i ≤ LargerSecondBlockCount q q' V i' := by
    apply card_le_card; intro j hj; simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt (hW.1.1 i i' hii'.le hi') hj.2⟩
  unfold aS; omega

theorem aS_lt_iff {i i' : ℕ} (hi : i < q) (hi' : i' < q) :
    aS q q' V i < aS q q' V i' ↔ i < i' := by
  constructor
  · intro h; by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h1 | h1
    · have := aS_lt hW h1 hi; omega
    · subst h1; omega
  · exact fun h => aS_lt hW h hi'

theorem Nx_le_right (i : ℕ) : LargerSecondBlockCount q q' V i ≤ q' := by
  unfold LargerSecondBlockCount; exact (card_filter_le _ _).trans (card_range q').le

theorem Ast_mem : Ast q q' V ∈ powersetCard q (range (q + q')) := by
  rw [mem_powersetCard]; constructor
  · intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have := Nx_le_right hW i; have := mem_range.1 hi; unfold aS; rw [mem_range]; omega
  · unfold Ast
    rw [card_image_of_injOn, card_range]
    intro i hi i' hi' h
    have hi := mem_range.1 (mem_coe.1 hi); have hi' := mem_range.1 (mem_coe.1 hi')
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := aS_lt hW h1 hi'; (try simp only at h); omega
    · have := aS_lt hW h1 hi; (try simp only at h); omega

theorem cA_Ast_aS_eq_self {i : ℕ} (hi : i < q) : cA (Ast q q' V) (aS q q' V i) = i := by
  have : (Ast q q' V).filter (· < aS q q' V i) = (range i).image (aS q q' V) := by
    ext x; simp only [Ast, mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i', hi', rfl⟩, h⟩; exact ⟨i', (aS_lt_iff hW hi' hi).1 h, rfl⟩
    · rintro ⟨i', hi', rfl⟩; exact ⟨⟨i', by omega, rfl⟩, (aS_lt_iff hW (by omega) hi).2 hi'⟩
  unfold cA; rw [this, card_image_of_injOn, card_range]
  intro a ha b hb h
  have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := aS_lt hW h1 (by omega); (try simp only at h); omega
  · have := aS_lt hW h1 (by omega); (try simp only at h); omega

theorem bC_Ast_aS_eq_Nx {i : ℕ} (hi : i < q) : bC (Ast q q' V) (aS q q' V i) = LargerSecondBlockCount q q' V i := by
  have h1 := cA_add_bC_eq_self (Ast q q' V) (aS q q' V i)
  rw [cA_Ast_aS_eq_self hW hi] at h1
  have h2 : aS q q' V i = i + LargerSecondBlockCount q q' V i := rfl
  omega

theorem Ast_valid : valid q q' V (Ast q q' V) := by
  have hAm := Ast_mem hW
  refine ⟨fun m l hml hln => ?_, fun m hmn => ?_⟩
  · rcases hml.lt_or_eq with hml | rfl
    swap; · exact le_rfl
    simp only
    by_cases hmA : m ∈ Ast q q' V <;> by_cases hlA : l ∈ Ast q q' V
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hmA
      obtain ⟨i', hi', rfl⟩ := mem_image.1 hlA
      have hi := mem_range.1 hi; have hi' := mem_range.1 hi'
      rw [show shuffleIndex q _ (aS q q' V i) = cA _ (aS q q' V i) from if_pos hmA,
        show shuffleIndex q _ (aS q q' V i') = cA _ (aS q q' V i') from if_pos hlA, cA_Ast_aS_eq_self hW hi, cA_Ast_aS_eq_self hW hi']
      exact hW.1.1 i i' ((aS_lt_iff hW hi hi').1 hml).le hi'
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hmA
      have hi := mem_range.1 hi
      rw [show shuffleIndex q _ (aS q q' V i) = cA _ (aS q q' V i) from if_pos hmA,
        show shuffleIndex q _ l = q + bC _ l from if_neg hlA, cA_Ast_aS_eq_self hW hi]
      have hj := bC_lt_right_of_notMem hAm hlA hln
      by_contra hc; push Not at hc
      have h1 : bC (Ast q q' V) l + 1 ≤ LargerSecondBlockCount q q' V i := by
        unfold LargerSecondBlockCount
        calc bC (Ast q q' V) l + 1 = (range (bC (Ast q q' V) l + 1)).card := (card_range _).symm
          _ ≤ _ := card_le_card fun j hj' => by
            have hj' := mem_range.1 hj'
            simp only [mem_filter, mem_range]
            exact ⟨by omega, lt_of_lt_of_le hc (hW.2.1 j _ (by omega) hj)⟩
      have h2 := bC_le_bC_of_le (Ast q q' V) hml.le
      rw [bC_Ast_aS_eq_Nx hW hi] at h2; omega
    · obtain ⟨i', hi', rfl⟩ := mem_image.1 hlA
      have hi' := mem_range.1 hi'
      rw [show shuffleIndex q _ (aS q q' V i') = cA _ (aS q q' V i') from if_pos hlA,
        show shuffleIndex q _ m = q + bC _ m from if_neg hmA, cA_Ast_aS_eq_self hW hi']
      by_contra hc; push Not at hc
      have h1 : LargerSecondBlockCount q q' V i' ≤ bC (Ast q q' V) m := by
        unfold LargerSecondBlockCount
        calc _ ≤ (range (bC (Ast q q' V) m)).card := card_le_card fun j hj' => by
              simp only [mem_filter, mem_range] at hj' ⊢
              by_contra hc2; push Not at hc2
              have := hW.2.1 _ j hc2 hj'.1
              simp only at this; linarith [hj'.2]
          _ = _ := card_range _
      have h2 := bC_lt_bC_of_notMem hmA hml
      rw [bC_Ast_aS_eq_Nx hW hi'] at h2; omega
    · rw [show shuffleIndex q _ m = q + bC _ m from if_neg hmA, show shuffleIndex q _ l = q + bC _ l from if_neg hlA]
      exact hW.2.1 _ _ (bC_lt_bC_of_notMem hmA hml).le (bC_lt_right_of_notMem hAm hlA hln)
  · simp only
    by_cases hmA : m ∈ Ast q q' V
    · rw [show shuffleIndex q _ m = cA _ m from if_pos hmA]
      exact hW.1.2 _ (cA_lt_left_of_mem hAm hmA)
    · rw [show shuffleIndex q _ m = q + bC _ m from if_neg hmA]
      exact hW.2.2 _ (bC_lt_right_of_notMem hAm hmA hmn)

end ex

theorem core (q q' : ℕ) (V : ℕ → ℝ) (hg : Gen q q' V) :
    ((powersetCard q (range (q + q'))).filter (fun A => valid q q' V A)).card =
      if IsOrderedOnBothBlocks q q' V then 1 else 0 := by
  split_ifs with hW
  · rw [card_eq_one]
    refine ⟨Ast q q' V, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨Ast_mem hW, Ast_valid hW⟩, ?_⟩⟩
    intro A hA; rw [mem_filter] at hA
    exact uniq hA.1 (Ast_mem hW) hg hA.2 (Ast_valid hW)
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun A hA hv => hW (valid_W hA hv)

end ArtinGaloisProofs.z6tri
end
