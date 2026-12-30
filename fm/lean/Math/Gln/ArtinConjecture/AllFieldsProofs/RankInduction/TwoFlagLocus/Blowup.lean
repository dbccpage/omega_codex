import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupFlag
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

def WTurnHead : Prop :=
  ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k → ∀ e : ℕ,
    ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e) ≤
        (sat (J₃ O k S b 1 e) (centre' O k 𝔶 S b)).comap (flagHom O k) ∧
      ((blk D b).locus 𝔶 S).comap (turn O D _ e) ≤
        (sat (J₃ O k S (k + 1 + b) (-1) e) (centre' O k 𝔶 S (k + 1 + b))).comap (flagHom O k)

variable {O D k}

theorem tied_eq_k {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} {b : ℕ} (hb : b + 2 * D.b ≤ k) :
    (tied D (k + 1 + b)).locus 𝔶 S = (tied D b).locus 𝔶 S := by
  have := (tied_eq (O := O) (𝔶 := 𝔶) (S := S) (n := k + k + 1) (D := D) (b := b) (j := 0) ⟨k, by ring⟩
    (by rw [half_eq]; exact hb)).1
  rwa [half_eq] at this

theorem wBlow_of (hC : WClosedHead O D k) (hS : WDomSplitHead O D k) (hF : WDomFlagHead O D k)
    (hT : WTurnHead O D k) : WBlowHead O D k := by
  intro 𝔶 S U b hb
  obtain ⟨c₁, c₂, c₃⟩ := hC S b hb
  have hb' : k + 1 + b + 2 * D.b ≤ k ∨ k < k + 1 + b := Or.inr (by omega)
  have ht := tied_prime U (Or.inl hb : b + 2 * D.b ≤ k ∨ k < b)
  have ht' := tied_prime U hb'
  have te := tied_eq_k (O := O) (𝔶 := 𝔶) (S := S) hb
  refine ⟨split_clause U (Or.inl hb) c₁ (hS 𝔶 S U b hb).1, split_clause U hb' c₂ (hS 𝔶 S U b hb).2, fun e => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · exact (flag_comap_le ht).trans (hF 𝔶 S U b hb e).1
    · intro r hr
      unfold twoFlags at hr
      rw [half_eq, mem_sat ht] at hr
      obtain ⟨u, hu, hur⟩ := hr
      have le := sup_le (blk_locus_le_flag U (Or.inl hb) (c₃ e).1) (hT 𝔶 S U b hb e).1 hur
      rw [Ideal.mem_comap, map_mul] at le
      rw [Ideal.mem_comap]
      refine sat_cancel (centre'_prime ht) (fun h => hu ?_) le
      rw [← comap_centre'_flag b]; exact h
  · apply le_antisymm
    · exact (flag_comap_le ht').trans (hF 𝔶 S U b hb e).2
    · intro r hr
      rw [mem_sat ht] at hr
      obtain ⟨u, hu, hur⟩ := hr
      have le := sup_le (hT 𝔶 S U b hb e).2 (blk_locus_le_flag U hb' (c₃ e).2) hur
      rw [Ideal.mem_comap, map_mul] at le
      rw [Ideal.mem_comap]
      refine sat_cancel (centre'_prime ht') (fun h => hu ?_) le
      rw [← te, ← comap_centre'_flag (k + 1 + b)]; exact h

theorem wBlow_split_of (hC : WClosedHead O D k) (hS : WDomSplitHead O D k) :
    ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k →
      (sat (J₂ O k S b) (centre' O k 𝔶 S b)).comap (splitHom O k) = (split D b k).locus 𝔶 S ∧
      (sat (J₂ O k S (k + 1 + b)) (centre' O k 𝔶 S (k + 1 + b))).comap (splitHom O k) =
        (split D (k + 1 + b) k).locus 𝔶 S := by
  intro 𝔶 S U b hb
  obtain ⟨c₁, c₂, -⟩ := hC S b hb
  exact ⟨split_clause U (Or.inl hb) c₁ (hS 𝔶 S U b hb).1,
    split_clause U (Or.inr (by omega)) c₂ (hS 𝔶 S U b hb).2⟩

end ArtinAllFieldsProofs.TwoFlagLocus.B
