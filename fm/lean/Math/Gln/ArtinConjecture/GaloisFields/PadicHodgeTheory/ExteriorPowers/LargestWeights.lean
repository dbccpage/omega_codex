import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
open Finset

theorem exists_eq_mul_of_mem_stepWeights {b κ : ℕ} {x : ℤ} (h : x ∈ ArtinGalois.Data.stepWeights b κ) : ∃ j : ℤ, -(b : ℤ) ≤ j ∧ j ≤ b ∧ x = j * κ := by
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_def.2 hj)
  exact ⟨j, h1, h2, rfl⟩

theorem filter_stepWeights (b κ i : ℕ) (hκ : 0 < κ) (hi : i ≤ 2 * b + 1) :
    (ArtinGalois.Data.stepWeights b κ).filter (fun x => (κ : ℤ) * ((b : ℤ) - i) < x) =
      (range i).val.map fun k : ℕ => ((b : ℤ) - (k : ℤ)) * κ := by
  have e : (Finset.Icc (-(b : ℤ)) b).filter (fun j => (b : ℤ) - i < j) = (range i).image fun k : ℕ => (b : ℤ) - k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(b - j).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hκ' : (0 : ℤ) < κ := by exact_mod_cast hκ
  rw [ArtinGalois.Data.stepWeights, Multiset.filter_map]
  have : (Finset.Icc (-(b : ℤ)) b).val.filter ((fun x => (κ : ℤ) * ((b : ℤ) - i) < x) ∘ fun j => j * κ) =
      ((Finset.Icc (-(b : ℤ)) b).filter (fun j => (b : ℤ) - i < j)).val := by
    rw [Finset.filter_val]
    congr 1
    funext j
    simp only [Function.comp, eq_iff_iff]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [this, e, Finset.image_val_of_injOn (fun x _ y _ h => by simpa using h), Multiset.map_map]
  rfl

theorem top_sum {α : Type} [Fintype α] [DecidableEq α] (a : α → ℤ) (b κ i : ℕ) (hκ : 0 < κ)
    (hi : i ≤ 2 * b + 1) (ha : univ.val.map a = ArtinGalois.Data.stepWeights b κ) :
    let T := univ.filter fun l => (κ : ℤ) * ((b : ℤ) - i) < a l
    T.card = i ∧ 2 * ∑ l ∈ T, a l = κ * i * (2 * b + 1 - i) ∧
      ∀ I : Finset α, I.card = i → ∑ l ∈ I, a l ≤ ∑ l ∈ T, a l ∧ (∑ l ∈ I, a l = ∑ l ∈ T, a l → I = T) := by
  intro T
  have hF : (univ.val.map a).filter (fun x => (κ : ℤ) * ((b : ℤ) - i) < x) = T.val.map a := by
    rw [Multiset.filter_map]; rfl
  rw [ha, filter_stepWeights b κ i hκ hi] at hF
  have hcard : T.card = i := by
    have := congrArg Multiset.card hF
    simp only [Multiset.card_map, Finset.card_val, Finset.card_range] at this
    exact this.symm
  have hsum : ∑ l ∈ T, a l = ∑ k ∈ range i, ((b : ℤ) - k) * κ := (congrArg Multiset.sum hF).symm
  have hmem : ∀ l, ∃ j : ℤ, -(b : ℤ) ≤ j ∧ j ≤ b ∧ a l = j * κ := fun l =>
    exists_eq_mul_of_mem_stepWeights (ha ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val l))
  have hκ' : (0 : ℤ) < κ := by exact_mod_cast hκ
  have lo : ∀ l ∈ T, (κ : ℤ) * ((b : ℤ) - i) + κ ≤ a l := fun l hl => by
    have h := (Finset.mem_filter.1 hl).2
    obtain ⟨j, -, -, e⟩ := hmem l
    rw [e] at h ⊢
    have : (b : ℤ) - i < j := by nlinarith
    nlinarith
  have hi2 : ∀ l ∉ T, a l ≤ (κ : ℤ) * ((b : ℤ) - i) := fun l hl => by
    by_contra h
    exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
  refine ⟨hcard, ?_, fun I hI => ?_⟩
  · rw [hsum, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 := Finset.sum_range_id_mul_two i
    have h3 : ((∑ k ∈ range i, (k : ℤ)) * 2) = (i : ℤ) * ((i : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp
      · have := congrArg (fun x : ℕ => (x : ℤ)) h2
        push_cast [Nat.cast_sub h0] at this
        simpa using this
    nlinarith [h3]
  · have s1 := Finset.sum_sdiff (f := a) (Finset.inter_subset_left (s₁ := I) (s₂ := T))
    have s2 := Finset.sum_sdiff (f := a) (Finset.inter_subset_right (s₁ := I) (s₂ := T))
    rw [Finset.sdiff_inter_self_left] at s1
    rw [Finset.sdiff_inter_self_right] at s2
    have c1 := Finset.card_sdiff_add_card_inter I T
    have c2 := Finset.card_sdiff_add_card_inter T I
    rw [Finset.inter_comm] at c2
    have d : (I \ T).card = (T \ I).card := by omega
    have b1 : ∑ l ∈ I \ T, a l ≤ (I \ T).card • ((κ : ℤ) * ((b : ℤ) - i)) :=
      Finset.sum_le_card_nsmul _ _ _ fun l hl => hi2 l (Finset.mem_sdiff.1 hl).2
    have b2 : (T \ I).card • ((κ : ℤ) * ((b : ℤ) - i) + κ) ≤ ∑ l ∈ T \ I, a l :=
      Finset.card_nsmul_le_sum _ _ _ fun l hl => lo l (Finset.mem_sdiff.1 hl).1
    rw [nsmul_eq_mul] at b1 b2
    rw [d] at b1
    have hd0 : (0 : ℤ) ≤ (T \ I).card := by positivity
    refine ⟨by nlinarith, fun e => ?_⟩
    have : (T \ I).card = 0 := by
      by_contra h0
      have : (1 : ℤ) ≤ (T \ I).card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith
    have hIT : I \ T = ∅ := Finset.card_eq_zero.1 (d.trans this)
    exact Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 hIT) (by omega)

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
