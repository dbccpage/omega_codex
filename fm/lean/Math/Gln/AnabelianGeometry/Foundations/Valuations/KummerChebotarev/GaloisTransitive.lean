import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.SubfieldCount
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem galois_transitive_on_valuation_rings : GaloisTransitiveOnValuationRings := by
  intro E K _ _ _ _ hG w w' hww
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main E K hG w' w (fun a => by
    have := congrArg (fun V : ValuationSubring E => a ∈ V) hww
    simp only [ValuationSubring.mem_comap] at this
    exact this.symm.to_iff)
  exact ⟨σ, fun a => (hσ a).symm⟩

end G
end PadicSections
