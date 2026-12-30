import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.DecompositionFieldValues
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SimpleTransitivity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements

noncomputable section

namespace PadicSections
namespace K
namespace S3ValI

open Polynomial

theorem unif (hU : HyperellipticUniformizers.{0}) (hP : PlaceAtSomeChartPoint.{0}) {Om F : Type} [Field Om] [IsAlgClosed Om]
    [Field F] [Algebra Om F] {f : Om[X]} {g : ℕ} (C : KCurve Om F f) (hs : KSmooth f g)
    (V : B.HPlace Om F) : ∃ t, B.IsUnif V t := by
  obtain ⟨h1, h2, h3, h4⟩ := hU Om F f g C hs V
  rcases hP Om F f g C hs V with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨_, h2 a hab⟩
    · exact ⟨_, h1 a b hab hb⟩
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨_, h4 hw⟩
    · exact ⟨_, h3 w hw hw0⟩

end S3ValI

theorem proPCoverUnramified_of_arch (hT : ValuationSubringsConjugate₂) (hU : HyperellipticUniformizers.{0}) (hP : PlaceAtSomeChartPoint.{0})
    (hD : HyperellipticDivisorExistsUnique.{0}) : ProPCoverUnramified := by
  intro p g Om F E _ _ _ _ _ f C h V W hW a
  have : IsAlgClosed Om := h.closed
  have : IsGalois F E := PlacesSimplyTransitive.isGalois_algebraicClosure_functionField h
  have : Algebra.IsAlgebraic F E := h.alg
  obtain ⟨t, ht⟩ := S3ValI.unif hU hP C h.smooth V
  have hval : ∀ c : F, c ≠ 0 → ∃ k : ℤ, V.1.valuation c = V.1.valuation t ^ k := by
    intro c hc
    obtain ⟨⟨D, hDc⟩, _⟩ := hD Om F f g C h.smooth c hc
    exact ⟨D V, hDc V t ht⟩
  obtain ⟨WE, hWE⟩ := PlaceExtensionExistence.ext_exists (F := S3M Om F E p) (K := E) W
  have hov := PlacesSimplyTransitive.over_of hW hWE
  have hWE' : ∀ c : F, algebraMap F E c ∈ WE ↔ c ∈ V.1 := by
    intro c
    rw [IsScalarTower.algebraMap_apply F (S3M Om F E p) E]
    exact (hWE _).trans (hW c)
  have hA := ArchimedeanValueGroup.arch V.1 WE hWE' t hval
  obtain ⟨b, hb⟩ := S3ValI.arch hT F E inferInstance WE (algebraMap _ E a) hA (fun κ hκ =>
    (IntermediateField.mem_fixedField_iff _ _).1 a.2 κ (S3Base.stab_le p hov hκ))
  refine ⟨b, ?_⟩
  rw [← PlacesSimplyTransitive.val_eq_iff W WE hWE, ← IsScalarTower.algebraMap_apply]
  exact hb

end K
end PadicSections

end
