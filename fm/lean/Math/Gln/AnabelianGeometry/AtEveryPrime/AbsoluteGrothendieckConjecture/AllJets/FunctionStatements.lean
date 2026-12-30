import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient OneAtEveryPrime O3AtEveryPrime)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsOneCuspSenDerivativeAtEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop :=
  OneAtEveryPrime c ∧ IsSen p (ac p c.ρ) T

def SenOperatorBasicFactsAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → TlA p c.ρ T V

def SenOperatorWeightFactsAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → DerivativeWeightProps p c.ρ T V

def GenericOrGeneratorStatementAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), IsOpenNormalOverN V →
    (∃ (g : ℕ) (α β : Fin g → V), Gen p c.ρ V g α β ∧ V.index + 1 ≤ g) ∧
    ∃ V' : Subgroup c.F, Big V' ∧ V' ≤ V

def FunctionNormBoundAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → (∀ k : ℕ, IsOpenNormalOverN (st_M p V k)) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ∀ f ∈ Pol p (st_M p V k) j, ∀ C' : ℝ, (∀ y : c.F, ‖f y‖ ≤ C') → ∀ y : c.F, ‖T f y‖ ≤ C * (p : ℝ) ^ k * C'

def ConjugationShiftsByDirectionAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → ∀ q : c.F,
      ∃ a : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p c.ρ V {(1, 0), (0, 1)} a ∧
        (∀ φ ∈ HomsKillingCusps p V, ∀ m : c.F → ℂ_[p], (∀ v : V, m v = φ v) → a m = T (xt p V q φ) q) ∧
        ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), (fun y : c.F => f (q * y * q⁻¹)) ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) ∧
          ∀ V0 : Subgroup c.F, IsOpenNormalOverN V0 → (∀ z ∈ AbelianisationKernel p V0, z ∈ V ∧ ∀ y : c.F, f (z * y) = f z + f y) →
            ∀ z ∈ AbelianisationKernel p V0, T f (q * z * q⁻¹) = T (fun y : c.F => f (q * y * q⁻¹)) z + DifferenceContractionEnd a f (q * z * q⁻¹)

def DirectionExistsInnerModSquareAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    O3AtEveryPrime p c T →
    ∃ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l ∧ ∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalDegreeBelow 2)

def RelatorKillerIsCurlAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), IsOpenNormalOverN V →
    ∀ (g : ℕ) (α β : Fin g → V), Gen p c.ρ V g α β → 2 ≤ g → ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b),
    ∃ φ : Fin g × Bool → Fin g × Bool → c.F → ℂ_[p],
      (∀ r s : Fin g × Bool, (fun v : V => φ r s v) ∈ BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b) ∧ φ s r = -φ r s) ∧
      ∀ r : Fin g × Bool, ∀ w ∈ V, f (w * gn α β r) - f w = ∑ s : Fin g × Bool, rho α β s (φ r s) w

def KoszulClosedFamiliesAreBoundariesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), IsOpenNormalOverN V →
    ∀ (g : ℕ) (α β : Fin g → V), Gen p c.ρ V g α β → 3 ≤ g → ∀ j b : ℕ,
    (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b), ∃ e : Fin g × Bool → c.F → ℂ_[p], (∀ r : Fin g × Bool, e r ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b)) ∧
      ∀ v ∈ V, f v = ∑ r : Fin g × Bool, (tr (gn α β r) (e r) v - e r v)) ∧
    ∀ e : Fin g × Bool → c.F → ℂ_[p], (∀ r : Fin g × Bool, e r ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b)) →
      (∀ v ∈ V, ∑ r : Fin g × Bool, (tr (gn α β r) (e r) v - e r v) = 0) →
      ∃ u : Fin g × Bool → Fin g × Bool → c.F → ℂ_[p],
        (∀ r s : Fin g × Bool, u r s ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b) ∧ u s r = -u r s) ∧
        ∀ r : Fin g × Bool, ∀ v ∈ V, e r v = ∑ s : Fin g × Bool, (tr (gn α β s) (u r s) v - u r s v)

def HP_Cut_atEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, Big V → ∀ j b : ℕ, NilpotentPartScalarOnKernel p c.ρ T l V (TotalAndWeightOneDegreeBelow (j + 1) b) → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j b)

def DescentStep₂AtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V V' : Subgroup c.F, IsOpenNormalOverN V → IsOpenNormalOverN V' → V' ≤ V →
      ∀ (y : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (j b : ℕ), PYy p c.ρ T l V' y (TotalAndWeightOneDegreeBelow j b) → PYy p c.ρ T l V y (TotalAndWeightOneDegreeBelow j b)

def SquarefreeAnnihilatorOnKernelAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → ∀ j b n : ℕ,
      KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow j b) (PP (T - DifferenceContractionEnd l) n) → NilpotentPartScalarOnKernel p c.ρ T l V (TotalAndWeightOneDegreeBelow j b)

def VanishingOnLevelsAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ n b : ℕ, (∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow n b)) →
      ∀ V : Subgroup c.F, IsOpenNormalOverN V → Van p c.ρ V n b (PP (T - DifferenceContractionEnd l) (b + 1))

def TwoOperatorsStepAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → IsFiniteOrderOperator p c.ρ V 2 1 (PP (T - DifferenceContractionEnd l) 2) ∧
      ((∀ j : ℕ, Van p c.ρ V j 1 (PP (T - DifferenceContractionEnd l) 2)) → IsFiniteOrderOperator p c.ρ V 3 2 (PP (T - DifferenceContractionEnd l) 3))

def HighVanishingOperatorZeroAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), Big V →
    ∀ (a b : ℕ) (O : Module.End ℂ_[p] (c.F → ℂ_[p])), IsFiniteOrderOperator p c.ρ V a b O → Van p c.ρ V (a + 1) b O →
    ∀ j : ℕ, KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow j b) O

def VanishingOperatorIsFormAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), Big V →
    ∀ (a b : ℕ) (O : Module.End ℂ_[p] (c.F → ℂ_[p])), IsFiniteOrderOperator p c.ρ V a b O → Van p c.ρ V a b O → Kap p c.ρ V a b O

def AuxiliaryLinearStatementAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V V' : Subgroup c.F), Big V → IsOpenNormalOverN V' → V' ≤ V →
    ∀ (a : ℕ) (κ : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), SupportedInBidegrees p c.ρ V {d | d.1 + d.2 = a} κ →
    (∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow (a + 2) 1), ∀ z ∈ AbelianisationKernel p V', DifferenceContractionEnd κ f z = 0) →
    ∀ m : c.F → ℂ_[p], (fun v : V => m v) ∈ Mon p c.ρ V (a, 0) → κ m = 0

def DegreeTwoFormVanishesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    (∀ V : Subgroup c.F, IsOpenNormalOverN V → ExistsNilpotentPartFormula p c.ρ T l V (TotalDegreeBelow 2)) →
    (∀ V : Subgroup c.F, Big V → Kap p c.ρ V 2 1 (PP (T - DifferenceContractionEnd l) 2)) →
    ∀ V : Subgroup c.F, Big V → KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow 4 1) (PP (T - DifferenceContractionEnd l) 2)

def DegreeThreeFormVanishesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, Big V → KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow 5 1) (PP (T - DifferenceContractionEnd l) 2) →
    Kap p c.ρ V 3 2 (PP (T - DifferenceContractionEnd l) 3) → KillsKernelOnBidegrees p c.ρ V (TotalAndWeightOneDegreeBelow 5 2) (PP (T - DifferenceContractionEnd l) 3)

def LeadingFormRealizationAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (V : Subgroup c.F), IsOpenNormalOverN V →
    ∀ (g : ℕ) (α β : Fin g → V), Gen p c.ρ V g α β → ∀ (n : ℕ) (τ : List (Fin g × Bool) → ℂ_[p]), n ≤ 4 →
    (∀ u v : List (Fin g × Bool), u.length + v.length + 2 = n →
      ∑ i : Fin g, (τ (u ++ (i, false) :: (i, true) :: v) - τ (u ++ (i, true) :: (i, false) :: v)) = 0) →
    ∃ f ∈ Pol p V (n + 1), FactorsThroughCuspQuotient f ∧ (0 < n → f 1 = 0) ∧
      ∀ u : List (Fin g × Bool), u.length = n → SenOperatorTraceBound.dif (u.map (gn α β)) f = τ u

def DerivationStepAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverN V → ∀ j : ℕ, ∀ f ∈ Pol p V j, FactorsThroughCuspQuotient f →
      (f ∈ Submodule.span ℂ_[p] {e : c.F → ℂ_[p] | e ∈ Pol p V j ∧ FactorsThroughCuspQuotient e ∧ ∃ k : ℕ, e ∈ T.maxGenEigenspace (k : ℂ_[p])}) ∧
      (T - SemisimplePart T) f ∈ Pol p V j ∧ FactorsThroughCuspQuotient ((T - SemisimplePart T) f) ∧ (T - SemisimplePart T) f 1 = 0 ∧
      ((∀ v ∈ V, f v = 0) → ∀ v ∈ V, (T - SemisimplePart T) f v = 0) ∧
      (∀ u ∈ V, ∀ v ∈ V, (T - SemisimplePart T) f (u * v) =
        (T - SemisimplePart T) (fun y : c.F => f (y * v)) u + (T - SemisimplePart T) (fun y : c.F => f (u * y)) v) ∧
      ∀ j' : ℕ, ∀ f' ∈ Pol p V j', FactorsThroughCuspQuotient f' → (T - SemisimplePart T) (f * f') = (T - SemisimplePart T) f * f' + f * (T - SemisimplePart T) f'

def DepthFourInnerAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, Big V → ExistsNilpotentPartFormula p c.ρ T l V (TotalDegreeBelow 2) → ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow 4 1) →
      ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow 3 2)

def AuxiliaryFinalStatementAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, Big V → (∀ j : ℕ, ExistsNilpotentPartFormula p c.ρ T l V (TotalAndWeightOneDegreeBelow j 2)) →
      ∃ y : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ j : ℕ, PYy p c.ρ T l V y (TotalAndWeightOneDegreeBelow j j)

def DirectionFixedByOpenGroupAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    ∀ l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p c.ρ l →
    ∀ V : Subgroup c.F, Big V → NilpotentPartScalarOnKernel p c.ρ T l V (TotalAndWeightOneDegreeBelow 3 1) → ∀ φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p c.ρ V 0,
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H, ∀ m : c.F → ℂ_[p], (∀ v : V, m v = φ v) →
        σ • l m = l m

def AllJetsFromDepthThreeAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    O3AtEveryPrime p c T → NilpotentPartOnAllJets p c.ρ T

end

end AbsoluteGrothendieck.DepthThreeToAllJets
