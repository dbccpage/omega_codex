import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.DivisorProduct
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.PlacePushforward

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

section
variable {p : ℕ} {N : Subfield (Cl K)} (hLN : constantExtensionSubfield p K ≤ N)

theorem inclusion_algebraMap_closureConstantField (c : ClosureConstantField (K := K) p) :
    Subfield.inclusion hLN (@algebraMap _ (constantExtensionSubfield p K) _ _ (SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)) c) =
      @algebraMap _ N _ _ (SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans hLN)) c := by
  apply Subtype.ext
  rw [coe_subfield_inclusion, coe_algebraMap_subfieldInclusionAlgebra, coe_algebraMap_subfieldInclusionAlgebra]

theorem comap_comap_inclusion_constantExtension (w : ValuationSubring (Cl K)) :
    (w.comap (algebraMap N (Cl K))).comap (Subfield.inclusion hLN) =
      w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) := by
  ext z
  simp only [ValuationSubring.mem_comap]
  rw [algebraMap_constantExtensionSubfield_apply]
  rfl

def coverPlaceBelow (P' : letI := SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans hLN); B.HPlace (ClosureConstantField (K := K) p) N) :
    (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) :=
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ⟨P'.1.comap (Subfield.inclusion hLN), fun c => by
      rw [ValuationSubring.mem_comap, inclusion_algebraMap_closureConstantField]; exact P'.2.1 c, by
      obtain ⟨w, hw⟩ := ptAvgVal_ext (F := N) (E := Cl K) P'.1
      have hwt : w ≠ ⊤ := by
        rintro rfl; apply P'.2.2; rw [← hw]; ext z; exact ⟨fun _ => trivial, fun _ => trivial⟩
      rw [← hw, comap_comap_inclusion_constantExtension]
      exact comap_constantExtension_ne_top w hwt⟩

theorem coverPlace_resVal (P' : letI := SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans hLN); B.HPlace (ClosureConstantField (K := K) p) N) :
    (coverPlaceBelow hLN P').1 = P'.1.comap (Subfield.inclusion hLN) := rfl

theorem coverPlace_resOver (P' : letI := SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans hLN); B.HPlace (ClosureConstantField (K := K) p) N)
    (P : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) :
    coverValuationLiesOver P'.1 P.1 ↔ coverPlaceBelow hLN P' = P := by
  constructor
  · intro h
    apply Subtype.ext
    ext z
    rw [coverPlace_resVal, ValuationSubring.mem_comap]
    have := h (z : Cl K) z.2 (hLN z.2)
    exact this
  · intro h z hzL hzN
    rw [← h, coverPlace_resVal, ValuationSubring.mem_comap]
    rfl

end

theorem prod_zpow_eq_zpow_sum₄ {X G : Type} [CommGroup G] (b : G) (f : X → ℤ) (s : Finset X) :
    ∏ x ∈ s, b ^ f x = b ^ (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih => rw [Finset.prod_insert hy, Finset.sum_insert hy, ih, zpow_add]

theorem divisorProdPow_comp_eq_of_fiberwise_sum {X Y G : Type} [CommGroup G] (r : X → Y) (c : Y → G) (Db : X →₀ ℤ)
    (E : Y →₀ ℤ) (hE : ∀ P, E P = ∑ P' ∈ Db.support.filter (fun P' => r P' = P), Db P') :
    divisorProdPow (c ∘ r) Db = divisorProdPow c E := by
  rw [divisorProdPow_eq, divisorProdPow_eq]
  rw [← Finset.prod_fiberwise_of_maps_to (g := r) (t := Db.support.image r)
    (fun P' hP' => Finset.mem_image_of_mem r hP')]
  have h1 : ∀ P ∈ Db.support.image r,
      ∏ P' ∈ Db.support.filter (fun P' => r P' = P), (c ∘ r) P' ^ Db P' = c P ^ E P := by
    intro P _
    rw [hE P, ← prod_zpow_eq_zpow_sum₄]
    refine Finset.prod_congr rfl fun P' hP' => ?_
    rw [Function.comp_apply, (Finset.mem_filter.1 hP').2]
  rw [Finset.prod_congr rfl h1]
  symm
  refine Finset.prod_subset (fun P hP => ?_) (fun P _ hP => ?_)
  · rw [Finsupp.mem_support_iff, hE P] at hP
    obtain ⟨P', hP', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    exact Finset.mem_image.2 ⟨P', (Finset.mem_filter.1 hP').1, (Finset.mem_filter.1 hP').2⟩
  · rw [Finsupp.notMem_support_iff.1 hP, zpow_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections
