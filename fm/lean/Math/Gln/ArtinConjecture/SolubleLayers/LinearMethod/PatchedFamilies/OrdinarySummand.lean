import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.OpenIdeal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand.FreeQuotient
namespace ArtinSoluble.L.PatchedFamilies
open CategoryTheory ArtinGalois.Fam Filter
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} {n j cc : ℕ} {w : RamanujanSelberg.Pl D.K}

theorem eventually_summand (C : Cx D c (RamifiedHeckeFunction D c W0)) (hN : D.Neat) (hS : D.LevelSupportedAwayFromP) (hC : C.Spec2 W0) (n j : ℕ) :
    ∀ᶠ cc in atTop, Nonempty (Summand C n (aFree D c n j) cc) := by
  obtain ⟨πU, -, c1, hM⟩ := OrdinarySummand.heckeMatchingAtPowerIdeals_holds J D c W0 C hN hS hC n j
  obtain ⟨c2, hop⟩ := opUnif_holds J D c W0 n j
  filter_upwards [eventually_ge_atTop c1, eventually_ge_atTop c2] with cc h1 h2
  have htw := OrdinarySummand.twLim J D c W0 n j cc fun k => (hop k cc h2).2.2
  have hfin := fun k => (openFin_holds J D c n _ (aKOpen_holds J D c n j k)).2
  obtain ⟨w, hw, htf⟩ := id hN
  obtain ⟨F⟩ := OrdinarySummand.ccModelIn J D c W0 n j cc (hop 0 cc h2).2.1 (levelHasTorsionFreeFactor_holds D n cc w hw htf) htw
  exact OrdinarySummand.summand_free F htw hfin fun k => (OrdinarySummand.summand_open C hN (hfin k) (hop k cc h2) (hM cc h1 k)).some

theorem exists_isUpOperator_free (h1 : 1 ≤ cc) (h : TwAt D c W0 n (aFree D c n j) cc) (hw : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K} (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w π (normalizedActionOnCoefficients D c W0 n _ w π) ψ := OrdinarySummand.exists_isUpOperator h hπ

theorem exists_isPartialUpOperator_free (h1 : 1 ≤ cc) (h : TwAt D c W0 n (aFree D c n j) cc) (hw : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K} (hπ : IsUnif π) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ D.N - 1) :
    ∃ ψ, IsPartialUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w i π (normalisedDiagonalAction D c W0 n _ w i π) ψ :=
  OrdinarySummand.exists_isPartialUpOperator₂ h hπ i

end ArtinSoluble.L.PatchedFamilies
