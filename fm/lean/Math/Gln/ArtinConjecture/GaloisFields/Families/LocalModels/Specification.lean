import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.OperatorHypotheses
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpecificationUniformizer
open ArtinGalois.Fam

theorem exists_isUnif {B : Base} {D : Datum B} (w : RamanujanSelberg.Pl D.K) :
    ∃ π : w.adicCompletion D.K, IsUnif (D := D) π := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer D.K
  exact ⟨(π : w.adicCompletion D.K),
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π).trans hπ⟩

set_option maxHeartbeats 800000 in
theorem spec2_of_specAt {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (h : ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → C.SpecAt W0 πU n 𝔞) : C.Spec2 W0 := by
  unfold Cx.Spec2
  exact ⟨πU, hπ, h⟩

end ArtinGaloisProofs.SpecificationUniformizer

namespace ArtinGalois.Fam

theorem specificationUniformizer_holds : ArtinGalois.Fam.ComplexOfFiniteLevelAndLimit := by
  intro ha hb B D c W0 hN hS
  choose πU hπ using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => ArtinGaloisProofs.SpecificationUniformizer.exists_isUnif (D := D) w.1
  obtain ⟨C, hC⟩ := hb B D c W0 hN hS πU hπ (fun n 𝔞 h => ha B D c W0 hN hS πU hπ n 𝔞 h)
  exact ⟨C, ArtinGaloisProofs.SpecificationUniformizer.spec2_of_specAt W0 C πU hπ hC⟩

end ArtinGalois.Fam
