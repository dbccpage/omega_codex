import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicIrreducibleProducts

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']

theorem finiteDimensional_finite_field_extension : FiniteDimensional F F' := Module.Finite.of_finite

theorem isIntegral_finite_field_extension (x : F') : IsIntegral F x :=
  haveI := finiteDimensional_finite_field_extension (F := F) (F' := F'); IsIntegral.of_finite F x

def minpolyMonicIrreducible (x : F') : MonicIrreducible F :=
  ⟨minpoly F x, minpoly.monic (isIntegral_finite_field_extension x), minpoly.irreducible (isIntegral_finite_field_extension x)⟩

theorem splits_of_dvd (P : MonicIrreducible F) (hd : P.1.natDegree ∣ Module.finrank F F') :
    Splits (P.1.map (algebraMap F F')) := by
  have h1 := (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X P.2.2
    (n := Module.finrank F F')).mp hd
  have hc : Nat.card F ^ Module.finrank F F' = Fintype.card F' := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := F')]
  rw [hc] at h1
  refine (FiniteField.isSplittingField_sub F' F).splits.of_dvd ?_ (Polynomial.map_dvd _ h1)
  exact Polynomial.map_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card)

theorem minpoly_eq_of_root (P : MonicIrreducible F) {x : F'} (hx : aeval x P.1 = 0) : minpoly F x = P.1 :=
  (minpoly.eq_of_irreducible_of_monic P.2.2 hx P.2.1).symm

theorem fiber_card (P : MonicIrreducible F) (hd : P.1.natDegree ∣ Module.finrank F F') :
    (univ.filter (fun x : F' => minpolyMonicIrreducible x = P)).card = P.1.natDegree := by
  classical
  have hsep : P.1.Separable := PerfectField.separable_of_irreducible P.2.2
  have h := card_rootSet_eq_natDegree (K := F') hsep (splits_of_dvd P hd)
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe] at h
  rw [← h]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset]
  rw [mem_aroots]
  constructor
  · intro hx
    rw [← hx]
    exact ⟨(minpolyMonicIrreducible x).2.1.ne_zero, minpoly.aeval F x⟩
  · rintro ⟨_, hx⟩
    exact Subtype.ext (minpoly_eq_of_root P hx)

theorem image_eq : ((univ.image (minpolyMonicIrreducible (F := F) (F' := F')) : Finset (MonicIrreducible F)) : Set (MonicIrreducible F)) =
    {P : MonicIrreducible F | P.1.natDegree ∣ Module.finrank F F'} := by
  classical
  ext P
  simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact minpoly.degree_dvd (isIntegral_finite_field_extension x)
  · intro hd
    have hs := splits_of_dvd P hd
    have hdeg : degree (P.1.map (algebraMap F F')) ≠ 0 := by
      rw [degree_map]; exact (Irreducible.degree_pos P.2.2).ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [eval_map_algebraMap] at hx
    exact ⟨x, Subtype.ext (minpoly_eq_of_root P hx)⟩

end HasseDavenportLift
end G
end PadicSections
