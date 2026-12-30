import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (X : HyperbolicMarkedExtension p Y.g 0) (m : Z.E →* X.E)
def IsFaithfulQuotientMap : Prop := Continuous m ∧ Function.Surjective m ∧ m.ker = Z.κ.ker ⊓ Z.pr.ker ∧ (∃ φ : Y.Q ≃ₜ* X.F, ∀ q, m (Z.j q) = X.M.j (φ q)) ∧ ∀ e, ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e (X.χ (X.M.π (m e)))
abbrev GeometricImageCharacterKernel : Subgroup X.E := Z.pr.ker.map m ⊓ (X.χ.comp X.M.π.toMonoidHom).ker
end
def FaithfulQuotientExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), ∃ X m, IsFaithfulQuotientMap Z X m
def ForallFaithfulQuotient (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (_ : HigherBaseExtension Z) (X : HyperbolicMarkedExtension p Y.g 0), (Z.E →* X.E) → Prop) : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ Y Z W => ∀ X m, IsFaithfulQuotientMap Z X m → GeometricKernelIrreducibleLayers Z → T p Y Z W X m
def FaithfulQuotientFinitelyGenerated : Prop := ForallFaithfulQuotient fun _ _ _ Z _ X m => (∀ e ∈ Z.pr.ker, IsOfFinOrder (X.χ (X.M.π (m e)))) → X.IsGeometricSubgroup (GeometricImageCharacterKernel Z X m) ∧ X.HasFinitelyGeneratedFibreAction (GeometricImageCharacterKernel Z X m)
def FaithfulQuotientNoFiniteOrbit : Prop := ForallFaithfulQuotient fun p _ _ Z _ X m => (∀ e ∈ Z.pr.ker, IsOfFinOrder (X.χ (X.M.π (m e)))) → X.FiniteOrbitTrivialOrCuspidal (GeometricImageCharacterKernel Z X m) ∧ IrreducibleOnCofinalLayers p (kernelConjSet X (GeometricImageCharacterKernel Z X m))
def FaithfulQuotientRigidity : Prop := ForallFaithfulQuotient fun p _ _ Z W X m => ∀ x, ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.B), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ (∀ e ∈ W.De x, Z.pr e ∈ padicInertiaSubgroup p → ∃ t : H, t.1.1 = Z.pr e ∧ s t = X.M.π (m e)) ∧
  ∀ h ζ, IsCharacterModIntegers h → IsSenSemisimplePartFunctional h ζ → CommutesModuloSubgroup (ζ ∘ₗ LinearMap.funLeft _ _ s) ((GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom) ⊥
def IrreducibleLayersExtensionStatement : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ Y Z W => GeometricKernelIrreducibleLayers Z → (∀ e ∈ Z.pr.ker, ∀ u, ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e u → IsOfFinOrder u) → (∃ x, ∃ e ∈ W.De x, ∃ u, Z.pr e ∈ padicInertiaSubgroup p ∧ ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e u ∧ ¬ IsOfFinOrder u) → ∀ e, Z.H2 e
def G2 : Prop := A0 fun p _ _ X D => IrreducibleOnCofinalLayers p (kernelConjSet X D) → ∀ (U : MarkedExtensions₂.Up X) (V : MarkedExtensions₂.Up U.fo), CofinalCommutatorIndependence U.fo (up D U) ∧ CofinalCommutatorIndependence V.fo (up (up D U) V)
def OfA : Prop := (MarkedExtensions₂.UnramifiedCharacters₃ → MarkedExtensions₂.SmallActionsFinitelyGenerated → FaithfulQuotientFinitelyGenerated) ∧ (K1 → FaithfulQuotientRigidity) ∧ (InertiaCharacterExtendsGlobally → FaithfulQuotientExists → FaithfulQuotientFinitelyGenerated → FaithfulQuotientNoFiniteOrbit → FaithfulQuotientRigidity → InertiaActionGroupTheorem 0 → IrreducibleLayersExtensionStatement) ∧ (OneLayerGivesAllLayers → IR.G0 → IrreducibleLayersFiniteIndex → IrreducibleKernelCurveConditions → IrreducibleLayersExtensionStatement → InfiniteInertiaCriterion) ∧ (K1 → MarkedExtensions₂.SurfaceGroupCuspidalElements → MarkedExtensions₂.MovingCuspBasicProperties → MarkedExtensions₂.FrameExtendsToAllLevels → TwoStepPuncturingDataExists → G0 → G2 → CuspTowerSemisimplePointStatement → TripodInertiaStatement → CharacterPointExists → InertiaActionGroupTheorem 0)
end ProPGrothendieck.IR.J2
