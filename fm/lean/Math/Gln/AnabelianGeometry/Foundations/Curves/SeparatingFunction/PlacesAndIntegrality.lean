import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdNineDPlace_holds : TranscendentalVanishesAtSomePlace := by
  intro K F _ _ _ t ht
  let A : Subring F := (Algebra.adjoin K {t}).toSubring
  let tA : A := ⟨t, Algebra.subset_adjoin rfl⟩
  have hI : Ideal.span {tA} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have hu' : t * (u : F) = 1 := congrArg Subtype.val hu
    have hmem : (u : F) ∈ Algebra.adjoin K {t} := u.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    apply ht
    refine ⟨X * q - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · have hq' : aeval t q = (u : F) := hq
      simp [hq', hu']
  obtain ⟨V, hVA, hVI⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, fun c => hVA (Subalgebra.algebraMap_mem _ c), ?_⟩
  have : t ∈ V.nonunits := hVI ⟨tA, Ideal.subset_span rfl, rfl⟩
  exact V.mem_nonunits_iff.1 this

theorem grdNineDInt_holds : IntegralOfMemValuationRings := by
  intro k₁ L _ _ _ t x hx
  let R : Subring L := (integralClosure (Algebra.adjoin k₁ {t}) L).toSubring
  by_contra hn
  have hxR : x ∉ R := fun h => hn h
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  apply hxV
  refine hx V (fun c => hRV ?_) (hRV ?_)
  · exact (integralClosure (Algebra.adjoin k₁ {t}) L).algebraMap_mem
      (⟨algebraMap k₁ L c, Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin k₁ {t})
  · exact (integralClosure (Algebra.adjoin k₁ {t}) L).algebraMap_mem
      (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k₁ {t})

end G
end PadicSections
