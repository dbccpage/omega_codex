import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.PowerSeriesEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.Enlargement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly
variable [ArtinGalois.Fam.CanP]
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

theorem seed_pt (fi : FIn) (i : 𝓦.I) (k : 𝓦.Kf) : ∃ x, (hW.𝓕 i k).LiesOverAnchor x := by
  have hs : ArtinGalois.Fam.Seed (hW.A i) (hW.c k) (hW.φ i) := hW.seed i (hW.c k) (hW.big k)
  have ho : (hW.𝓕 i k).χ0.IsOrigin :=
    (((fi.familyAxis B (hW.D i) (hW.A i) (hW.c k) (hW.φ i) hs).2 (hW.𝔊 i k) (hW.𝓕 i k).can).2 (hW.𝓕 i k)).1
  obtain ⟨x, hx, -⟩ := (fi.familyGermAtOrigin₂ B (hW.D i) (hW.c k) (hW.𝔊 i k) (hW.φ i) (hW.𝓕 i k) ho).2.1
  exact ⟨x, hx⟩

set_option maxHeartbeats 800000 in
theorem map_eT_heckePolynomial (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (w : ℕ → RamanujanSelberg.Pl (hW.D i).K)
    (hw : ArtinGalois.Fam.Off (hW.D i) w) : ((hW.𝓕 i k₀).FamilyHeckePolynomial w).map (eT hW i hk) = (hW.𝓕 i k).FamilyHeckePolynomial w := by
  obtain ⟨f, hf1, hf2, hf3⟩ := ArtinGalois.ReciprocityTheoremAssembly.coefficientEnlargementAll_holds fi B (hW.D i) (hW.A i) (hW.c k₀) (hW.c k) (hc hW hk) (hW.φ i)
    (hW.𝔊 i k₀) (hW.𝔊 i k) (hW.𝓕 i k₀) (hW.𝓕 i k) (hW.seed i _ (hW.big k₀)) (hW.seed i _ (hW.big k))
  obtain ⟨x, hx⟩ := seed_pt hW fi i k
  have := noeth fi (hW.𝓕 i k)
  have e : f = eT hW i hk :=
    rigid fi (hW.𝓕 i k₀) f (eT hW i hk) (fun s => by rw [hf1, eT_alg hW fi i hk]) x (hf3 x hx)
      ((hW.enl i k₀ k hk).2.2 x hx)
  rw [← e]
  exact hf2 w hw

end ArtinGaloisProofs.AnchorLifting
