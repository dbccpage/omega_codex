import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.ConjugationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.ConjugationMeasure
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DiagonalConjugation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

theorem conjPreservesMeasureEmbedding_main {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ} (g : GlobalChoices k) (hr : 2 * r < N) (x₁ x₃ : AdelicUpperUnipotent k r) :
    ∃ T : ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) → ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)),
    MeasurePreserving T (bM g N r) (bM g N r) ∧ MeasurableEmbedding T ∧
    ∀ b, ubA g N r (T b) = (dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * ubA g N r b * dg N r (x₁ : RamanujanSelberg.G k r) x₃ := by
  have inj : ∀ b b', ubA g N r b = ubA g N r b' → b = b' := fun b b' h => by
    have h' := ArtinGaloisProofs.DiagonalConjugationMeasure.yfull_inj h
    exact Prod.ext (funext fun p => Subtype.ext (congrFun (congrArg Prod.fst h') p)) (congrArg Prod.snd h' :)
  obtain ⟨T, hT, -, eT⟩ := ArtinGaloisProofs.DiagonalConjugationMeasure.exists_bijective_ubA_eq_conj g hr x₁ x₃
  obtain ⟨U, hU, -, eU⟩ := ArtinGaloisProofs.DiagonalConjugationMeasure.exists_bijective_ubA_eq_conj g hr x₁⁻¹ x₃⁻¹
  simp only [Subgroup.coe_inv] at eU
  have hUT : ∀ b, U (T b) = b := fun b => inj _ _ (by
    rw [eU, eT, ← ArtinGaloisProofs.DiagonalConjugationMeasure.blockDiagonalElement_inv hr]
    group)
  have hTU : ∀ b, T (U b) = b := fun b => inj _ _ (by
    rw [eT, eU, ← ArtinGaloisProofs.DiagonalConjugationMeasure.blockDiagonalElement_inv hr]
    group)
  exact ⟨T, hT, (⟨⟨T, U, hUT, hTU⟩, hT.measurable, hU.measurable⟩ :
    ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) ≃ᵐ _).measurableEmbedding, eT⟩

end ArtinGaloisProofs.DiagonalConjugation

theorem ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.conjPreservesMeasureEmbedding_holds : ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding
  intro k _ _ g N r _ hr x₁ x₃
  exact ArtinGaloisProofs.DiagonalConjugation.conjPreservesMeasureEmbedding_main g hr x₁ x₃
