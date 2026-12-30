import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.OrbitParametrisation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Set
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut
variable {k : Fld} [NumberField k] [IsCMField k]

instance borelSpace_unipotentAdelic (N : ℕ) : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩

instance measurableMul_unipotentAdelic (N : ℕ) : MeasurableMul (AdelicUpperUnipotent k N) :=
  ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩

instance constSMulSub (N : ℕ) (H : Subgroup (AdelicUpperUnipotent k N)) : MeasurableConstSMul H (AdelicUpperUnipotent k N) :=
  ⟨fun c => (continuous_const_mul (c : AdelicUpperUnipotent k N)).measurable⟩

lemma smulInv (N : ℕ) (μ : Measure (AdelicUpperUnipotent k N)) [μ.IsMulLeftInvariant] (H : Subgroup (AdelicUpperUnipotent k N)) :
    SMulInvariantMeasure H (AdelicUpperUnipotent k N) μ :=
  ⟨fun c s hs => measure_preimage_mul μ (c : AdelicUpperUnipotent k N) s⟩

lemma countable_rational_unipotent (N : ℕ) : Countable ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) := by
  refine Function.Injective.countable (f := fun c => (MonoidHom.mem_range.mp c.2).choose) ?_
  intro c d h
  have e1 := (MonoidHom.mem_range.mp c.2).choose_spec
  have e2 := (MonoidHom.mem_range.mp d.2).choose_spec
  simp only at h
  rw [h] at e1
  exact Subtype.ext (Subtype.ext (e1.symm.trans e2))

lemma countable_unipotentRational (g : GlobalChoices k) (N : ℕ) : Countable ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) := by
  have := countable_rational_unipotent (k := k) N
  refine Function.Injective.countable (f := fun c : (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N) =>
    (⟨c.1, c.2.1.2⟩ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N))) ?_
  intro c d h
  simp only at h
  exact Subtype.ext (Subtype.mk.inj h)

end ArtinGaloisProofs.OrbitalDecomposition
