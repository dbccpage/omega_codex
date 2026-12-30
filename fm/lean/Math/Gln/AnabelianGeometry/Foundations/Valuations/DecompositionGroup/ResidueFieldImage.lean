import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.RootCongruence

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

theorem residueField_natCast_card_eq_zero {K L : Type} [Field K] [Field L] [Algebra K L] (u : ValuationSubring L) (q : ℕ)
    [Finite (IsLocalRing.ResidueField (u.comap (algebraMap K L)))]
    (hcard : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap K L))) = q) :
    ((q : ℕ) : IsLocalRing.ResidueField u) = 0 := by
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (u.comap (algebraMap K L)))
  have hqb : ((q : ℕ) : IsLocalRing.ResidueField (u.comap (algebraMap K L))) = 0 := by
    rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero _
  rw [← map_natCast (IsLocalRing.ResidueField.map (comapValuationInclusion₂ (K := K) u)), hqb, map_zero]

theorem exists_congr_comap_of_pow_card_eq_self {K L : Type} [Field K] [Field L] [Algebra K L] (u : ValuationSubring L) (q : ℕ)
    (hq : 1 < q) [Finite (IsLocalRing.ResidueField (u.comap (algebraMap K L)))]
    (hcard : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap K L))) = q) (X : u)
    (hX : X ^ q = X) : ∃ k, X - comapValuationInclusion₂ (K := K) u k ∈ IsLocalRing.maximalIdeal u := by
  classical
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (u.comap (algebraMap K L)))
  let ι := IsLocalRing.ResidueField.map (comapValuationInclusion₂ (K := K) u)
  have hP0 := FiniteField.X_pow_card_sub_X_ne_zero (K' := IsLocalRing.ResidueField u) hq
  have hPdeg := FiniteField.X_pow_card_sub_X_natDegree_eq (K' := IsLocalRing.ResidueField u) hq
  set T := (Polynomial.X ^ q - Polynomial.X : Polynomial (IsLocalRing.ResidueField u)).roots.toFinset
    with hT
  have hroot : ∀ r : IsLocalRing.ResidueField u, r ^ q = r → r ∈ T := by
    intro r hr
    rw [hT, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [hr]
  have hsub : Finset.univ.image ι ⊆ T := by
    intro r hr
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hr
    apply hroot
    rw [← map_pow]
    congr 1
    have := FiniteField.pow_card z
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  have hTc : T.card ≤ (Finset.univ.image ι).card := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard]
    calc T.card ≤ Multiset.card _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = q := hPdeg
  have heq := Finset.eq_of_subset_of_card_le hsub hTc
  have hrX : IsLocalRing.residue u X ∈ T := hroot _ (by rw [← map_pow, hX])
  rw [← heq] at hrX
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hrX
  obtain ⟨k, rfl⟩ := IsLocalRing.residue_surjective z
  refine ⟨k, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue] at hz
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hz, sub_self]

end FamCut
end G
end PadicSections
