import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem card_residueField_eq_card_of_pow_fixed (M k3 : Type) [Field M] [Field k3] [Algebra k3 M]
    [Finite k3] (v : ValuationSubring M) (hk : ∀ c : k3, algebraMap k3 M c ∈ v)
    (hu : ∀ u ∈ v, v.valuation (u ^ Nat.card k3 - u) < 1) :
    Nat.card (IsLocalRing.ResidueField v) = Nat.card k3 := by
  classical
  have := Fintype.ofFinite k3
  have hqF : Fintype.card k3 = Nat.card k3 := (Nat.card_eq_fintype_card).symm
  let ι : k3 →+* v := (algebraMap k3 M).codRestrict v.toSubring hk
  let φ : k3 →+* IsLocalRing.ResidueField v := (IsLocalRing.residue v).comp ι
  have hinj : Function.Injective φ := φ.injective
  have hroot : ∀ r : IsLocalRing.ResidueField v, r ^ Nat.card k3 = r := by
    intro r
    obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have := hu u u.2
    simpa using this
  have hq1 : 1 < Nat.card k3 := by rw [← hqF]; exact Fintype.one_lt_card
  have hsurj : Function.Surjective φ := by
    intro r
    by_contra hr
    push Not at hr
    let Z : Finset (IsLocalRing.ResidueField v) := insert r (Finset.univ.image φ)
    have hZ : Z.val ⊆ (X ^ Nat.card k3 - X : (IsLocalRing.ResidueField v)[X]).roots := by
      intro x _
      rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq1), IsRoot.def, eval_sub,
        eval_pow, eval_X, sub_eq_zero]
      exact hroot x
    have h1 := card_le_degree_of_subset_roots hZ
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hq1] at h1
    have hnot : r ∉ Finset.univ.image φ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun c hc => hr c hc
    have h2 : Z.card = Nat.card k3 + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, hqF]
    omega
  exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm

end KummerReductionSourceData
end G
end PadicSections
