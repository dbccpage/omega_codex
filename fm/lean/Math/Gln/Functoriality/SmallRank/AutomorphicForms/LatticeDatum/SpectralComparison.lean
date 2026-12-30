import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Defs
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def EmbedsInCochains (g : Glob (A0 E n).ArchimedeanGLProduct (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
    (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (N : Submodule ℂ M.Y) (Zs : Submodule ℂ g.π.E) : Prop :=
  ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y)
structure IsSpectralComparison (g : Glob (A0 E n).ArchimedeanGLProduct (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
    (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (cor : Submodule ℂ g.π.E → Cusp E (Fin (n + 1)) → Prop) : Prop where
  ex : ∀ Zs, g.π.IrrSub Zs → ∃ Pi, cor Zs Pi
  irr : ∀ Zs Pi, cor Zs Pi → g.π.IrrSub Zs ∧ Pi.Unitary
  fn : ∀ Zs Pi Pi', cor Zs Pi → cor Zs Pi' → Pi = Pi'
  inj : ∀ Zs Zs' Pi, cor Zs Pi → cor Zs' Pi → Zs = Zs'
  surj : ∀ Pi : Cusp E (Fin (n + 1)), Pi.Unitary → IsConjugateSelfDual₂ Pi → ∃ Zs, cor Zs Pi
  loc : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains g M i N Zs → ∀ w, ∃ j : (Pi.loc w).Y →ₗ[ℂ] M.Y, j ≠ 0 ∧
    (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)), (∀ u ≠ w, SimpleTraceFormula.cp u (e0 E (n + 1) x) = 1) →
      ∀ y, j ((Pi.loc w).π (SimpleTraceFormula.cp w (e0 E (n + 1) x)) y) = M.π x (j y)
  smo : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains g M i N Zs → EmbedsInCochains g M i N Zs' → Zs = Zs'
  inf : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j Y, OccursAlongFactor₂ X j Y → ∀ u₀ ≠ 0, ∀ φ,
    AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf ((A0 E n).φ j) = AutomorphicRepresentationsGL.pz φ ∧
      Pi.inf (ComplexEmbedding.conjugate ((A0 E n).φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
  same : ∀ Zs Zs' Pi Pi' (a : (E →+* ℂ) → Fin (n + 1) → ℤ), cor Zs Pi → cor Zs' Pi' → Pi.Wt a → Pi'.Wt a →
    ∀ X, IsArchComponent g X Zs → IsArchComponent g X Zs'
  occ : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧ ∃ u₀, u₀ ≠ 0 ∧
    ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
  orth : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → Zs ≠ Zs' → Zs ⟂ Zs'
  θ : ∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ Zs Pi, cor Zs Pi → ((∀ z ∈ Zs, I₀ z ∈ Zs) ↔ IsConjugateSelfDual₂ Pi)
end UnitaryTraceFormula
