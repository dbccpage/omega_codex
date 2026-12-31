import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Periodisation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
attribute [local instance] complexPlaceLinearOrder
namespace S
def HeckePowerProductIdentity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)), IsLevel J →
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
  ∀ (P : MvPolynomial (V × Fin (n + 1)) ℂ) (m : ℕ) (v : (L2A d).E),
    SimpleTraceFormula.Op (L2f d) d.μf (CompactIdempotent.eK d.μf (CompactIdempotent.K1 J)) ((SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V P) ^ m) (SimpleTraceFormula.Op (L2f d) d.μf (φ ∘ e0 E (n + 1)) v)) =
      SimpleTraceFormula.Op (L2f d) d.μf (hP V (P ^ m) φ ∘ e0 E (n + 1)) v
end S
end TwistedTraceFormula
