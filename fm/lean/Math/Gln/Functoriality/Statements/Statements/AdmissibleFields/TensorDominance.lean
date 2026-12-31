import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified LineDom)
section
variable {x : Pt}
def hgP (θ : ℝ) (φ : Par x) : ℝ := (φ.map fun a => ((locOf x).dim a.1 : ℝ) * max (a.2 - θ) 0).sum
def ParameterMajorizedBy (φ ψ : Par x) : Prop := ∀ θ, hgP θ φ ≤ hgP θ ψ
def unramifiedLinePart (φ : Par x) : Par x := φ.filter fun a => IsUnramifiedIrreducible a.1.1
def AbP (φ : Par x) : Prop := ∀ a ∈ φ, a.1.1.1 1 = 1
def RamifiedSupportIndependent (φ : Par x) : Prop := ∀ T ≤ (sup φ).filter (fun a => ¬ IsUnramifiedIrreducible a.1.1), T ≠ 0 →
  ∃ g ∈ LocalInertiaGroup x.k x.P, (T.map fun a => a.1.1.1 g).prod ≠ 1
end
def SupportEqOfDominance : Prop := ∀ (x : Pt) (φ : Par x), ParameterMajorizedBy (sup φ) φ → sup φ = φ
def ParameterRestrictionLaws : Prop := ∀ (x y : Pt) (s : G), WeilDeligneTheory.Ov x y s → ∀ φ ψ : Par x, (∀ θ, hgP θ (resP x y s φ) = hgP θ φ) ∧
  resP x y s (tenP φ ψ) = tenP (resP x y s φ) (resP x y s ψ) ∧ resP x y s (φ + ψ) = resP x y s φ + resP x y s ψ ∧
  ((∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) → unramifiedLinePart (resP x y s φ) = resP x y s (unramifiedLinePart φ) ∧ (AbP (resP x y s φ) ↔ AbP φ) ∧
    (RamifiedSupportIndependent (resP x y s φ) ↔ RamifiedSupportIndependent φ))
def ConvL : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (m n : ℕ) (T : Types k (2 * m + 1)) (b x₀ : ℝ),
  IsUnramifiedCMField k → 1 ≤ n → n ≤ m → (2 * m + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ f, κ0 ≤ l.st f) → ∀ φ : CD T.S n, φ.Bd b →
  IsNiceConverseDatum T l φ x₀ → ∃ A : AutomorphicTensorProduct.Isob k, rank A = n ∧ φ.Concl A ∧ ∀ v ∉ T.S, PS ((φ.D v).bind supp) → RamifiedProductsRamified ((φ.D v).bind supp) →
    CyclicBaseChange.CentresDominated (unramifiedSegments ((φ.D v).bind CMBaseChange.sg)) (unramifiedSegments (CMBaseChange.isobaricSegments A v))
def TensorDominanceUnramifiedLines : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π₁ π₂ : CF k) (B : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k),
  π₁.f.Unitary → π₂.f.Unitary → IsWeakTensorProduct₂ {π₁} {π₂} B → CyclicBaseChange.IsSplitPrincipalSeriesAt {π₁, π₂} v → RamifiedProductsRamified (isobaricSupport B v) →
  CyclicBaseChange.CentresDominated (unramifiedSegments (CMBaseChange.cgM (CMBaseChange.isobaricSegments {π₁} v) (CMBaseChange.isobaricSegments {π₂} v))) (unramifiedSegments (CMBaseChange.isobaricSegments B v))
def HgD : Prop := ∀ (k : Fld) [NumberField k] (X Z : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) (θ : ℝ),
  CyclicBaseChange.hg θ (CMBaseChange.isobaricSegments X v) = hgP θ ((isobaricFamily X).fin v) ∧ CyclicBaseChange.hg θ (unramifiedSegments (CMBaseChange.isobaricSegments X v)) = hgP θ (unramifiedLinePart ((isobaricFamily X).fin v)) ∧
  (PS (isobaricSupport X v) ↔ AbP ((isobaricFamily X).fin v)) ∧ (PS (isobaricSupport X v) → (RamifiedSupportIndependent ((isobaricFamily X).fin v) → RamifiedProductsRamified (isobaricSupport X v)) ∧ (PS (isobaricSupport Z v) →
    CyclicBaseChange.hg θ (CMBaseChange.cgM (CMBaseChange.isobaricSegments X v) (CMBaseChange.isobaricSegments Z v)) = hgP θ (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v)) ∧
    CyclicBaseChange.hg θ (unramifiedSegments (CMBaseChange.cgM (CMBaseChange.isobaricSegments X v) (CMBaseChange.isobaricSegments Z v))) = hgP θ (unramifiedLinePart (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v)))))
def TensorDominanceAbelianParameters : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (X Z B : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  AbP ((isobaricFamily (X + Z)).fin v) → AbP ((isobaricFamily (X + Z)).fin (cv v)) →
  ParameterMajorizedBy (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v)) ((isobaricFamily B).fin v) ∧
  (TensorDominanceUnramifiedLines → RamifiedSupportIndependent ((isobaricFamily B).fin v) → ParameterMajorizedBy (unramifiedLinePart (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v))) (unramifiedLinePart ((isobaricFamily B).fin v)))
def TensorDominance (K : Fld) [NumberField K] : Prop := ∀ (X Z B : AutomorphicTensorProduct.Isob K) v, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  ParameterMajorizedBy (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v)) ((isobaricFamily B).fin v)
def TensorDominanceCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], TensorDominance k
def TensorDominanceAdmissible : Prop := AdA fun K _ => TensorDominance K
def SplittingExtensionExists : Prop := AdA fun K _ => ∀ (A : AutomorphicTensorProduct.Isob K) (v : AutomorphicTensorProduct.Pl K), ∃ (k L : Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField L)
  (h : K ≤ L) (h' : k ≤ L) (x : AutomorphicTensorProduct.Pl L), Base k ∧ SolStep k L ∧ und h x = v ∧ SplitIn h' (und h' x) ∧ SplitIn h' (cv (und h' x)) ∧
  ∀ P hP, und h' (PolarisedDeformation.pt L P hP).v = und h' x ∨ und h' (PolarisedDeformation.pt L P hP).v = cv (und h' x) →
    ∀ u ∈ Ine P ⊓ Gal L, ∀ g, SolubleTowers.N.wS A P (g * u) = SolubleTowers.N.wS A P g
def PrescribedCharacterExists : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (P : Ideal Zb) (hP : P.IsMaximal) (n : ℕ), GalOver k L →
  SplitIn h (und h (PolarisedDeformation.pt L P hP).v) → ∃ (ψ : Gal L →* ℂˣ) (u : Gal L) (ζ : ℂˣ), SolubleTowers.HasFiniteLevel₅ ψ ∧ (u : G) ∈ Ine P ∧ n < orderOf ζ ∧
    (∀ g : Gal L, (g : G) ∈ Dec P → ψ g = 1) ∧
    ∀ t ∈ Gal k, t ∉ Gal L → ∀ g : Gal L, (g : G) = t * u * t⁻¹ → ψ g = ζ
def DominanceOverSolubleExtension : Prop := ∀ (k L : Fld) [NumberField k] [IsCMField k] [NumberField L] (h : k ≤ L) (x : AutomorphicTensorProduct.Pl L) (X Z B : AutomorphicTensorProduct.Isob L), Base k →
  SolStep k L → SplitIn h (und h x) → SplitIn h (cv (und h x)) → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  (∀ y, und h y = und h x ∨ und h y = cv (und h x) → ∀ a ∈ (isobaricFamily (X + Z)).fin y, IsUnramifiedIrreducible a.1.1) →
  ParameterMajorizedBy (tenP ((isobaricFamily X).fin x) ((isobaricFamily Z).fin x)) ((isobaricFamily B).fin x)
def TensorSphericalEverywhere (K : Fld) [NumberField K] : Prop := ∀ X Z : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, AutomorphicTensorProduct.IsSatakeTensor (fun _ => True) X Z B
def TenOf : Prop := AdA fun K _ => TensorDominance K → TensorSphericalEverywhere K
def ClassicalTensorClause : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : Fld) [NumberField k] (σ : k ≃+* K), SolubleTowers.Adm k → TensorSphericalEverywhere k → RamanujanSelberg.C2 K
end AdmissibleField.In
