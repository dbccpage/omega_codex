import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.HilbertMetricInvariance
open ArtinGalois.TFan ArtinGalois.TFanR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem closure_pres (Ω : Set E) (A : E ≃L[ℝ] E) (hA : ∀ x ∈ Ω, A x ∈ Ω) {z : E} (hz : z ∈ closure Ω) :
    A z ∈ closure Ω :=
  map_mem_closure A.continuous hz hA

theorem upperRatio_map_equiv (Ω : Set E) (A : E ≃L[ℝ] E) (hA : ∀ x ∈ Ω, A x ∈ Ω) (hA' : ∀ x ∈ Ω, A.symm x ∈ Ω) (x y : E) :
    birkhoffGauge Ω (A x) (A y) = birkhoffGauge Ω x y := by
  unfold birkhoffGauge
  congr 1
  ext M
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := closure_pres Ω A.symm hA' h2
    simpa [map_sub, map_smul] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := closure_pres Ω A hA h2
    simpa [map_sub, map_smul] using this

end ArtinGaloisProofs.HilbertMetricInvariance

namespace ArtinGalois.TFanR

theorem coneDistInvariant_holds : ArtinGalois.TFanR.ConeDistInvariant := by
  unfold ArtinGalois.TFanR.ConeDistInvariant
  intro E _ _ Ω A hA hA' x y
  unfold hd
  rw [ArtinGaloisProofs.HilbertMetricInvariance.upperRatio_map_equiv Ω A hA hA' x y, ArtinGaloisProofs.HilbertMetricInvariance.upperRatio_map_equiv Ω A hA hA' y x]

end ArtinGalois.TFanR
