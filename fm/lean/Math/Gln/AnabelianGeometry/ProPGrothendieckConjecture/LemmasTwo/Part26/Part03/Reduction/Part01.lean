import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.MainResults
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K κ P E E' : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [Group E] [Group E'] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) (j' : P →* E') (π' : E' →* (κ ≃ₐ[K] κ))
def CarriesOuterActionModulo (α : P → P) (N : Subgroup P) : Prop := ∀ e e', π e = π' e' → ∃ q, ∀ y z z', j z = e * j y * e⁻¹ → j' z' = e' * j' (α y) * e'⁻¹ → (q * α z * q⁻¹)⁻¹ * z' ∈ N
def ActionsAgreeNearOne₂ {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {M : IntermediateField (Qb p) Ω} (ι : κ →+* Qb p) (h : Ge M →* P) (N : Subgroup P) : Prop :=
  ∃ S : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ S, γ z = z) → ∀ e, ExtendsImageOnConstants ι π γ e → ∃ q, ActsByRelation h γ fun y z => ∀ w, j w = e * j y * e⁻¹ → (q * z * q⁻¹)⁻¹ * w ∈ N
end
def LF : Prop := ForallGaloisExtensionData fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π => ¬ p ∣ g - 1 → (∃ v, HasGoodReductionAt₂ M v) → IsMotivicExtension p j π → ActionsAgreeNearOne₂ j π ι h (ProPQuotientKernel p ⊤)
def PrimeToPLayers : Prop := ForallGaloisExtensionData fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π => ¬ p ∣ g - 1 → (∃ v, HasGoodReductionAt₂ M v) → IsMotivicExtension p j π → ∀ O, IsOpenCharacteristicSubgroup O → ¬ p ∣ O.index → ActionsAgreeNearOne₂ j π ι h (ProPQuotientKernel p O)
def ModelProfiniteGroup : Prop := ForallGaloisExtensionData fun p _ _ K κ _ P E _ _ _ _ _ _ _ _ _ _ M ι h j π => ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (φ : E →* E') (π' : E' →* (κ ≃ₐ[K] κ)),
  Continuous φ → Function.Surjective φ → φ.ker = (MaxProPUnramifiedKernel M ∅ p).map (j.comp h) → π'.comp φ = π → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π' → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : MeasureValuedCocycles.Pf F) (i : P →* F) (ϖ : F →* (κ ≃ₐ[K] κ)),
    IsGaloisExtensionByGroup i ϖ ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} i ϖ ∧ ActionsAgreeNearOne₂ i ϖ ι h ⊥ ∧ CarriesOuterActionModulo j π i ϖ id (ProPQuotientKernel p ⊤)
def OpenPartToGaloisGroup : Prop := ForallGaloisExtensionData fun p _ _ K κ _ P _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ (F : Type) [Group F] [TopologicalSpace F] [MeasureValuedCocycles.Pf F] (i : P →* F) (ϖ : F →* (κ ≃ₐ[K] κ)) O, IsGaloisExtensionByGroup i ϖ → IsOpenCharacteristicSubgroup O → ActionsAgreeNearOne₂ i ϖ ι h ⊥ → ActionsAgreeNearOne₂ j π ι h (ProPQuotientKernel p O) → CarriesOuterActionModulo j π i ϖ id (ProPQuotientKernel p ⊤) → CarriesOuterActionModulo j π i ϖ id (ProPQuotientKernel p O)
def FirstProLGroupStatement : Prop := ForallGroupOfCompleteCurve fun _ _ _ _ P _ _ _ _ _ _ _ => ∃ S : Finset P, Dense (Subgroup.closure (S : Set P) : Set P)
def A2 (R : ∀ (K κ P E E' : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → (P →* E') → (E' →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ForallGaloisGroupExtensions fun K κ P E _ _ _ _ _ _ _ j π => ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [MeasureValuedCocycles.Pf E'] j' π', IsGaloisExtensionByGroup j' π' → R K κ P E E' j π j' π'
def TwoCurvesOneProLGroup : Prop := A2 fun K _ P _ _ _ _ _ _ _ _ _ _ _ j π j' π' => ∀ (l p p' : ℕ) [Fact l.Prime], l ≠ 2 → IsSubPadic l K → ¬ commutator P ≤ ProPQuotientKernel l ⊤ → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p' Set.univ {{1}} j' π' → CarriesOuterActionModulo j π j' π' id (ProPQuotientKernel l ⊤) → ∃ α : P ≃ₜ* P, CarriesOuterActionModulo j π j' π' α ⊥
def ProLGroupLimitStatement : Prop := A2 fun _ _ P _ _ _ _ _ _ _ _ _ _ _ j π j' π' => (∃ S : Finset P, Dense (Subgroup.closure (S : Set P) : Set P)) → (∀ (l : ℕ) [Fact l.Prime], (∀ O, IsOpenCharacteristicSubgroup O → (∃ n, O.index = l ^ n) → CarriesOuterActionModulo j π j' π' id O) → CarriesOuterActionModulo j π j' π' id (ProPQuotientKernel l ⊤)) ∧
  ((∀ O, IsOpenCharacteristicSubgroup O → ∃ α : P ≃ₜ* P, CarriesOuterActionModulo j π j' π' α O) → ∃ α : P ≃ₜ* P, CarriesOuterActionModulo j π j' π' α ⊥)
def SecondProLGroupStatement : Prop := A2 fun _ _ P _ _ _ _ _ _ _ _ _ _ _ j π j' π' => ∀ (α : P ≃ₜ* P) p, Subgroup.center P = ⊥ → CarriesOuterActionModulo j π j' π' α ⊥ → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j' π' → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π
def OuterActionImplications : Prop := (L1 → X.E.L2 → LayerAuxiliaryLemma → E2 → CenterlessWithSurfaceGroupLayers → LayerFromLayer → ProPQuotientCocyclesPass → EnoughRamifiedLayers → TailsGiveRigidCharacters₂ → O0 → LF) ∧ (LF → PrimeToPLayers) ∧ (ProPGrothendieck.HyperbolicCurves.NonabelianMapGeometricIff → CenterlessWithSurfaceGroupLayers → ModelProfiniteGroup ∧ OpenPartToGaloisGroup) ∧ (T0 → CenterlessWithSurfaceGroupLayers → PrimeToPLayers → ModelProfiniteGroup → OpenPartToGaloisGroup → FirstProLGroupStatement → TwoCurvesOneProLGroup → ProLGroupLimitStatement → SecondProLGroupStatement → C1) ∧ (CurveGroupIsMotivic → C0)
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
