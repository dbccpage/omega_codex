import Gln.ArtinConjecture.GaloisFields.Families.Counting.HeckeOperatorExistence
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CommutingOperatorsNebentypus
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem exOps {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (hPM : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
      (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) ∧
      (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ)) :
    Nonempty (LevelOperatorChoice W0 f cc πU) :=
  ⟨{ T := fun w i => (exT (W0 := W0) f cc w i).choose
     U := fun w => (exU (W0 := W0) f cc w.1 (πU w) (hπ w)).choose
     P := fun w i => if h : i ≤ B.b + 1 then ((hPM w.1 w.2).1 i h).choose else 0
     M := fun w i => if h : i ≤ B.b then ((hPM w.1 w.2).2 i h).choose else 0
     hT := fun w i => (exT (W0 := W0) f cc w i).choose_spec
     hU := fun w => (exU (W0 := W0) f cc w.1 (πU w) (hπ w)).choose_spec
     hP := fun w i h => by simp only [dif_pos h]; exact ((hPM w.1 w.2).1 i h).choose_spec
     hM := fun w i h => by simp only [dif_pos h]; exact ((hPM w.1 w.2).2 i h).choose_spec }⟩

end ArtinGaloisProofs.CommutingOperatorsNebentypus

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.countInN4_holds : ArtinGalois.Fam.CountInN4 := by
  intro hPM hC B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  obtain ⟨c1, hc1⟩ := hC B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  obtain ⟨c2, hc2⟩ := hPM B D c W0 n f
  refine ⟨max c1 c2, fun cc hcc => ?_⟩
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (hc2 cc (le_of_max_le_right hcc))
  exact ⟨o, hc1 cc (le_of_max_le_left hcc) o⟩
