import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Conclusion
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L
open Main
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bl : Base B.p}

theorem Given.hasRho (h : Given Δ c Bl) (h2 : PartB2 Δ) (M : Model G Bl) : R.HasRho M.Y := M.l61 h.partF h2

theorem Given.crystalline (h : Given Δ c Bl) (h2 : PartB2 Δ) (hc : Δ.Large c) (low : G.D.F = Δ.d9.F) (M : Model G Bl) {P : Ideal AlgebraicIntegers₃}
    (hP : ArtinGalois.Data.Over B.p P) : M.Crystalline P := h.crystalline_of h2 hc (Crys.statement _) (fun _ => h.hasRho h2) low M hP

theorem Given.fixedPrimes (h : Given Δ c Bl) (h2 : PartB2 Δ) (hc : Δ.Large c) (low : G.D.F = Δ.d9.F) (M : Model G Bl) : R.FixedPrimes M.Y :=
  Fix.fixedPrimes h.partF h2 h.2 h.3 (fun _ _ M => M.l61 h.partF h2) hc low M

theorem middleAt (hF : FamilyTheorems) (h2 : PartB2 Δ) (hL : Linear Δ.d8) : MiddleAt Δ := by
  intro c hc G low
  obtain ⟨Bl, hB⟩ := exists_base Δ
  have h := given (c := c) hF h2 hL hB
  obtain ⟨M⟩ := h.model G
  exact ⟨_, M.toMain, M.hecke, h.hasRho h2 M, h.fixedPrimes h2 hc low M, fun _ => h.crystalline h2 hc low M⟩

end ArtinSoluble.L
