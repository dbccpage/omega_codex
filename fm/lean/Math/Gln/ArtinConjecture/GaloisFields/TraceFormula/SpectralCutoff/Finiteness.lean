import Gln.ArtinConjecture.GaloisFields.Parts.Part08
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

theorem qFin : QFin := by
  intro hH k k' L K _ _ _ _ hS T hb
  obtain ⟨Tw, -, -, -⟩ := hH.1.ne k hb 3 0 Nat.prime_three ⟨1, rfl⟩
  obtain ⟨A₀, hA₀⟩ := hH.1.a4 k k' L K hS T hb
  let gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨0, 0, fun _ => 0, ∅, 0, 0⟩
  let D : ArtinGalois.PW.WeightMassData T Tw := ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  obtain ⟨C, -, hC⟩ := hA₀ A₀ le_rfl
  have h4 := hC 1 Tw 1 gc D
  refine ⟨h4.rank, fun R Q => ?_⟩
  obtain ⟨C', -, hC'⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  obtain ⟨K₁, hK⟩ := (hC' 1 Tw 1 gc D).count
  refine ((hK (max Q 1) (le_max_right _ _)).1).subset fun π hπ => ⟨?_, ?_⟩
  · have : R ≤ 2 * max A₀ R + 1 := by omega
    exact le_trans hπ.1 this
  · exact le_trans hπ.2 (le_max_left _ _)
end ArtinGaloisProofs.a12_fin5z
