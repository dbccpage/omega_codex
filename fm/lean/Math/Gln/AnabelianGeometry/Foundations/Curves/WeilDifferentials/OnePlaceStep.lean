import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ResidueBasis
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.LinearFunctionals
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepUp

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finrank_weilDifferential_add_place (D : HDiv k F) (V : HPlace k F) (t : F) (ht : IsUnif V t)
    (hV : 1 ≤ V.deg) (hfd : FiniteDimensional k (LSp (D + Finsupp.single V 1))) :
    (FiniteDimensional k (WeilDifferentialsOfDivisor D) ↔ FiniteDimensional k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1))) ∧
    (FiniteDimensional k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1)) →
      Module.finrank k (WeilDifferentialsOfDivisor D) + Module.finrank k (LSp (D + Finsupp.single V 1)) =
        Module.finrank k (WeilDifferentialsOfDivisor (D + Finsupp.single V 1)) + Module.finrank k (LSp D) + V.deg) := by
  obtain ⟨e, hmem, hA, hind⟩ := adeleSpaceAddPlace_holds D V t ht hV
  rw [riemannRochSpace_eq_comap_diagonal] at hfd
  rw [weilDifferentialsOfDivisor_eq_annihilator, weilDifferentialsOfDivisor_eq_annihilator, riemannRochSpace_eq_comap_diagonal, riemannRochSpace_eq_comap_diagonal]
  rw [hA] at hfd ⊢
  exact finrank_annihilatorOfSupRange_sup_span (RepartitionInclusion k F) (DiagonalRepartitionMap k F) V.deg (RrA D) e hfd
    (fun i => ⟨⟨e i, mem_repartitionSpace_of_mem_repartitions (hmem i)⟩, rfl⟩) hind

end G
end PadicSections
