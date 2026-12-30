import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev complexPlaceLinearOrder (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) : LinearOrder (A0 E n).I :=
  { LinearOrder.lift' (Fintype.equivFin (A0 E n).I) (Fintype.equivFin (A0 E n).I).injective with
    toDecidableEq := (A0 E n).dec
    compare_eq_compareOfLessAndEq := fun a b => by
      have h := (LinearOrder.lift' (Fintype.equivFin (A0 E n).I)
        (Fintype.equivFin (A0 E n).I).injective).compare_eq_compareOfLessAndEq a b
      convert h using 2 }
attribute [local instance] complexPlaceLinearOrder
structure TestFn (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : Prop where
  testFnLocallyConstantCompactSupport : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ
  inv : ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → ∀ x, φ (j * x) = φ x ∧ φ (x * j) = φ x
  reg : ∀ x, φ x ≠ 0 → (SimpleTraceFormula.cp u ((star x)⁻¹ * x)).val.charpoly.Separable
def IsLevel (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) : Prop :=
  (∀ w, IsOpen (J w : Set (GLv (Fin (n + 1)) w)) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) ∧
  Set.Finite {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))}
def Adm (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (B : AutomorphicTensorProduct.Isob E) : Prop :=
  2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n + 1 ∧ (∀ w, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) → AutomorphicTensorProduct.SphI B w) ∧
  ∀ τ : E →+* ℂ, (B.bind fun π => π.f.inf τ) = Finset.univ.val.map fun i => -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)
def TwistedTraceDistribution (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))}
    (I : Module.End ℂ M.Y) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : ℂ :=
  2 * UnitaryTraceFormula.TwistedEllipticSum (A0 E n) d.g.μf l.χ (φ ∘ e0 E (n + 1)) - SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (φ ∘ e0 E (n + 1)))
def TwistedTraceIdentityCMField : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n)
  (l : AlgebraicWeight₂ (A0 E n)) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (i : M.Y →ₗ[ℂ] _) (I : Module.End ℂ M.Y),
  UnitaryLift.Unr E → (n + 1) / 2 + 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  IsHarm d.g (cfP l.hw) 1 M i I →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ), u ∉ V → UnitaryLift.cP u ∉ V → (∀ w ∈ V, AutomorphicTensorProduct.Split w) →
    (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) → AutomorphicTensorProduct.Split u → TestFn J u φ →
    ∀ P : MvPolynomial (V × Fin (n + 1)) ℂ, (∀ B ∈ 𝒟, evP V P (fun w => AutomorphicTensorProduct.satI B w) = 0) →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ m : ℕ, ‖TwistedTraceDistribution d l I (hP V (P ^ m) φ)‖ ≤ C * η ^ m
end TwistedTraceFormula
