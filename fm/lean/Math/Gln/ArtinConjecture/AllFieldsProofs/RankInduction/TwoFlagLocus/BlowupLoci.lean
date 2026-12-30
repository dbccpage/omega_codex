import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupDivisor
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

theorem half_eq : (k + k + 1) / 2 = k := by omega

theorem tied_std {b₀ : ℕ} (h : b₀ + 2 * D.b ≤ k ∨ k < b₀) : (tied D b₀).Std (k + k + 1) b₀ :=
  ⟨fun _ _ _ => rfl, fun v hv => ⟨hv, ⟨k, by ring⟩, not_false, by rw [half_eq]; exact h⟩⟩

theorem split_std (b₀ : ℕ) : (split D b₀ k).Std (k + k + 1) b₀ :=
  ⟨fun _ _ _ => rfl, fun _ hv => absurd hv (Set.notMem_empty _)⟩

theorem blk_std (b₀ : ℕ) : (blk D b₀).Std (k + k + 1) b₀ :=
  ⟨fun _ _ _ => rfl, fun _ hv => absurd hv (Set.notMem_empty _)⟩

theorem split_ideal_le_tied {R : Type} [CommRing R] [Algebra O R] (b₀ : ℕ) (P : Loc D.K (k + k + 1) R) :
    (split D b₀ k).ideal O P ≤ (tied D b₀).ideal O P := by
  refine Ideal.span_le.2 fun r hr => Ideal.subset_span ?_
  cases hr with
  | w => exact .w
  | tri v g i l h => exact .tri v g i l h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | zero j h => exact .zero j h
  | cut v g i l h =>
    obtain ⟨j, ⟨hv, rfl⟩, hj⟩ := h
    exact .half v g i l hv ⟨_, by rw [half_eq]; rfl, hj⟩
  | half v g i l h _ => exact absurd h (Set.notMem_empty _)
  | tie v g i l h => exact absurd h (Set.notMem_empty _)
  | modp a h u => exact .modp a h u

theorem blk_ideal_le_tied {R : Type} [CommRing R] [Algebra O R] (b₀ : ℕ) (P : Loc D.K (k + k + 1) R) :
    (blk D b₀).ideal O P ≤ (tied D b₀).ideal O P := by
  refine Ideal.span_le.2 fun r hr => Ideal.subset_span ?_
  cases hr with
  | w => exact .w
  | tri v g i l h => exact .tri v g i l h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | zero j h => exact .zero j h
  | cut v g i l h => exact .cut v g i l h
  | half v g i l h _ => exact absurd h (Set.notMem_empty _)
  | tie v g i l h => exact absurd h (Set.notMem_empty _)
  | modp a h u => exact .modp a h u

variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev}

theorem tied_prime (U : IsUnobstructed₃ 𝔶 S) {b₀ : ℕ} (h : b₀ + 2 * D.b ≤ k ∨ k < b₀) : ((tied D b₀).locus 𝔶 S).IsPrime :=
  (U.nice (U.at_of_std (tied_std h))).prime

theorem sat_split_tied (U : IsUnobstructed₃ 𝔶 S) {b₀ : ℕ} (h : b₀ + 2 * D.b ≤ k ∨ k < b₀) :
    sat ((split D b₀ k).all O _ S) ((tied D b₀).locus 𝔶 S) = (split D b₀ k).locus 𝔶 S := by
  have ht := U.at_of_std (tied_std (D := D) (k := k) h)
  have N := U.nice ht
  have le : (split D b₀ k).locus 𝔶 S ≤ (tied D b₀).locus 𝔶 S :=
    locus_mono (split_ideal_le_tied b₀ _) le_rfl U U (split_std b₀).valid ht
  exact U.sat_eq (U.at_of_std (split_std b₀)) ⟨N.prime, le, N.le, N.avoids⟩

theorem sat_blk_tied (U : IsUnobstructed₃ 𝔶 S) {b₀ : ℕ} (h : b₀ + 2 * D.b ≤ k ∨ k < b₀) :
    sat ((blk D b₀).all O _ S) ((tied D b₀).locus 𝔶 S) = (blk D b₀).locus 𝔶 S := by
  have ht := U.at_of_std (tied_std (D := D) (k := k) h)
  have N := U.nice ht
  have le : (blk D b₀).locus 𝔶 S ≤ (tied D b₀).locus 𝔶 S :=
    locus_mono (blk_ideal_le_tied b₀ _) le_rfl U U (blk_std b₀).valid ht
  exact U.sat_eq (U.at_of_std (blk_std b₀)) ⟨N.prime, le, N.le, N.avoids⟩

end ArtinAllFieldsProofs.TwoFlagLocus.B
