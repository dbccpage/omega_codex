import Gln.ForMathlib.Elimination.Polynomial.Support

namespace Size

open MvPolynomial Set

variable {R K K' : Type*} [CommRing R] [Field K] [Field K'] {σ : GrowthScale} {s g : ℕ}

theorem map_mem_boundedFractions {R' : Type*} [CommRing R'] {φ : R →+* R'}
    (hφ : Function.Injective φ)
    {S : Set R} {S' : Set R'} (hS : MapsTo φ S S') {a : R} (ha : a ∈ boundedFractions g S) :
    φ a ∈ boundedFractions g S' := by
  obtain ⟨_, hp, q, hq, ne, rfl⟩ := ha
  exact ⟨_, map_mem_smallPolyValues φ hS hp, φ q, map_mem_smallPolyValues φ hS hq,
    (map_ne_zero_iff φ hφ).2 ne,
    (map_mul ..).symm⟩

theorem exists_mapsTo_mul_smallPolyValues {ι : Type*} {I : Finset ι} {z : ι → R} {S : Set R}
    (regular : ∀ q ∈ smallPolyValues g S, q ≠ 0 → q ∈ nonZeroDivisors R)
    (hz : ∀ i ∈ I, z i ∈ boundedFractions g S)
    (n : ℕ) : ∃ d ∈ smallPolyValues (n * (I.card * g + 2)) S, d ∈ nonZeroDivisors R ∧
      MapsTo (d * ·) (smallPolyValues n (z '' I ∪ S))
      (smallPolyValues (n * (I.card * g + 2)) S) := by
  obtain ⟨d, small, d_regular, clears⟩ := exists_common_denom_mem_nonZeroDivisors regular hz
  let T := smallPolyValues (I.card * g + 1) S
  have subset : smallPolyValues (I.card * g) S ⊆ T := smallPolyValues_mono (by lia) subset_rfl
  have generators : ∀ u ∈ z '' I ∪ S, d * u ∈ T := by
    rintro _ (⟨i, hi, rfl⟩ | hc)
    · exact subset (clears i hi)
    · exact mul_mem_smallPolyValues_add small (mem_smallPolyValues_self le_rfl hc)
  have power : d ^ n ∈ smallPolyValues (n * (I.card * g)) S :=
    pow_mem_smallPolyValues_mul small n
  refine ⟨d ^ n, smallPolyValues_mono (by lia) subset_rfl power, pow_mem d_regular n,
    fun a ha ↦ ?_⟩
  have cleared : d ^ n * a ∈ smallPolyValues n T :=
    pow_mul_mem_smallPolyValues_of_mul_mem (subset small) generators ha
  exact smallPolyValues_smallPolyValues_subset cleared

theorem mem_boundedFractions_of_mem_smallPolyValues_image [Nontrivial R] {ι : Type*}
    {I : Finset ι} {z : ι → R}
    {S : Set R} {a : R} (regular : ∀ q ∈ smallPolyValues g S, q ≠ 0 → q ∈ nonZeroDivisors R)
    (hg : g ≤ σ s)
    (card : I.card ≤ σ s) (hz : ∀ i ∈ I, z i ∈ boundedFractions g S)
    (ha : a ∈ smallPolyValues (σ s) (z '' I)) :
    a ∈ boundedFractions (σ (s + 3)) S :=
  have ⟨d, small, ne, clears⟩ := exists_mapsTo_mul_smallPolyValues regular hz (σ s)
  boundedFractions_mono (by small) subset_rfl
    ⟨_, clears (smallPolyValues_mono le_rfl subset_union_left ha), d, small,
      nonZeroDivisors.ne_zero ne, rfl⟩

theorem smallPolyValues_boundedFractions_subset [Nontrivial R] (hσ : σ.Absorbs id) {S : Set R}
    (regular : ∀ q ∈ smallPolyValues (σ s) S, q ≠ 0 → q ∈ nonZeroDivisors R) :
    smallPolyValues (σ s) (boundedFractions (σ s) S) ⊆ boundedFractions (σ (s + 10)) S := by
  intro a ha
  obtain ⟨T, subset, few, over_T⟩ := exists_card_le_mem_smallPolyValues_image (φ := id) (V := ∅)
    (by simpa using ha)
  have quotient : a ∈ boundedFractions (σ (s + 3 + 3)) S :=
    mem_boundedFractions_of_mem_smallPolyValues_image (z := id) regular (σ.mono le_self_add)
      (few.trans hσ.mul_two_pow_le) subset
      (by simpa using mem_smallPolyValues_of_le over_T le_self_add)
  exact mem_boundedFractions_of_le quotient (by omega)

section Field

variable {S : Set K}

theorem boundedFractions_subset_subfield {L : Subfield K} (hS : S ⊆ L) : boundedFractions g S ⊆ L :=
  fun a ha ↦ by
  obtain ⟨p, hp, q, hq, rfl⟩ := boundedFractions_eq_div.le ha
  exact div_mem (smallPolyValues_subset_subring hS hp) (smallPolyValues_subset_subring hS hq)

end Field

namespace SameRelations

variable {S : Set (K × K')} {a : K × K'}

theorem isUnit_of_mem_smallPolyValues_of_ne_zero (h : SameRelations g S)
    (ha : a ∈ Size.smallPolyValues g S) (ne : a ≠ 0) : IsUnit a := by
  have zero_iff := h a ha
  simp only [Prod.isUnit_iff, isUnit_iff_ne_zero, ne_eq, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero] at ne ⊢
  tauto

theorem mem_nonZeroDivisors (h : SameRelations g S) (ha : a ∈ Size.smallPolyValues g S)
    (ne : a ≠ 0) :
    a ∈ nonZeroDivisors (K × K') :=
  (h.isUnit_of_mem_smallPolyValues_of_ne_zero ha ne).mem_nonZeroDivisors

theorem smallFractions_eq_image2_div (h : SameRelations g S) :
    boundedFractions g S = image2 (· / ·) (Size.smallPolyValues g S)
    (Size.smallPolyValues g S) := by
  refine Subset.antisymm (fun a ⟨p, hp, q, hq, ne, eq⟩ ↦ ⟨p, hp, q, hq, ?_⟩) ?_
  · simp only [← eq, (h.isUnit_of_mem_smallPolyValues_of_ne_zero hq ne).mul_div_cancel_left]
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · exact mem_of_eq_of_mem
      (by ext <;> simp) (mem_boundedFractions_of_mem_smallPolyValues zero_mem_smallPolyValues)
  · exact ⟨p, hp, q, hq, ne, (h.isUnit_of_mem_smallPolyValues_of_ne_zero hq ne).mul_div_cancel p⟩

theorem eq_zero_iff_of_mem_boundedFractions (h : SameRelations g S)
    (ha : a ∈ boundedFractions g S) :
    a.1 = 0 ↔ a.2 = 0 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := h.smallFractions_eq_image2_div.le ha
  simp [h p hp, h q hq]

theorem fst_image_boundedFractions (h : SameRelations g S) :
    Prod.fst '' boundedFractions g S = boundedFractions g (Prod.fst '' S) := by
  rw [h.smallFractions_eq_image2_div, boundedFractions_eq_div, image_image2_distrib Prod.fst_div,
    ← RingHom.coe_fst,
    image_smallPolyValues]

theorem fst_mem_boundedFractions (h : SameRelations g S) (ha : a ∈ boundedFractions g S) :
    a.1 ∈ boundedFractions g (Prod.fst '' S) :=
  h.fst_image_boundedFractions.le (mem_image_of_mem _ ha)

protected theorem boundedFractions (hσ : σ.Absorbs id) (h : SameRelations (σ (s + 10)) S) :
    SameRelations (σ s) (boundedFractions (σ s) S) := fun _ ha ↦
  h.eq_zero_iff_of_mem_boundedFractions <| smallPolyValues_boundedFractions_subset hσ
    (fun _ ↦ (h.mono (σ.mono (by omega)) subset_rfl).mem_nonZeroDivisors) ha

end SameRelations

theorem sameRelations_image_algebraMap_union_pairs {R' L L' τ : Type*} [CommRing R'] [CommRing L]
    [CommRing L'] [Algebra R L] [Algebra R' L'] {S : Set (R × R')} {z : τ → L} {z' : τ → L'} :
    SameRelations g (Prod.map (algebraMap R L) (algebraMap R' L') '' S ∪ pairs z z') ↔
      ∀ P ∈ smallPolysOver g S τ,
        aeval z (map (RingHom.fst R R') P) = 0 ↔ aeval z' (map (RingHom.snd R R') P) = 0 := by
  rw [sameRelations_union_pairs_iff_eval_eq_zero, ← RingHom.coe_prodMap, ← image_map_smallPolysOver,
    forall_mem_image]
  simp only [map_map, eval_map, aeval_def, eval₂_map]
  rfl

end Size
