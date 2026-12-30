import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.StableComplementStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.StableComplement
open Cardinal ProPGrothendieck.SO
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def DL : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → #K ≤ 𝔠 → ForAllClosedSurfaceGroupActions p K fun _ s _ _ c => c → s
def SubPadicSemisimpleCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForAllClosedSurfaceGroupActions p K fun x s n i c => x → (s ∧ n ↔ c ∧ i)
def FinGenFieldSemisimpleCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → ForAllClosedSurfaceGroupActions p K fun _ s _ i c => i → (c ↔ s)
def SemisimpleCriterionExamples : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (¬ ForAllClosedSurfaceGroupActions p ℚ_[p] fun x s n _ _ => x → s → ¬ n) ∧ ∃ K : Subfield ℂ, IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ ¬ ForAllClosedSurfaceGroupActions p K fun _ s _ i _ => s → ¬ i
def IsFrobeniusAtValuation {k : Type} [Field k] (O : ValuationSubring k) (q : ℕ) (σ : RingAut k) : Prop := (∀ a, σ a ∈ O ↔ a ∈ O) ∧ (∀ a, ∃ m ≠ 0, (σ ^ (m : ℕ)) a = a) ∧ ∃ l n : ℕ, l.Prime ∧ n ≠ 0 ∧ q = l ^ n ∧ O.valuation l < 1 ∧
  ∀ a ∈ O, O.valuation (σ a - a ^ q) < 1 ∧ ∃ m, 1 ≤ m ∧ O.valuation (a - a ^ l ^ m) < 1
section
variable {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p →+* ℂ) (q : ℕ)
def IsWeightedFrobeniusBase {B : Type} [Group B] [TopologicalSpace B] (Γ : Subgroup B) (a : B) : Prop := a ∈ Subgroup.normalizer (Γ : Set B) ∧ ∃ (B' : Type) (_ : Group B') (_ : TopologicalSpace B') (_ : Pf B') (W : MarkedExtensions₂.FrobeniusGroupData₂ p B') (t : B' →ₜ* B) (x : B') (n : ℕ),
  MarkedExtensions₂.B.WeightsForIrreducibleSheaves W ∧ W.Ax ∧ W.ι = ι ∧ W.G.map t.toMonoidHom = Γ ∧ n ≠ 0 ∧ (x, (q : ℝ) ^ n) ∈ W.Ph ∧ (a ^ n)⁻¹ * t x ∈ Γ
def IsPureOnAllLayers {Q : Type} [Group Q] [TopologicalSpace Q] (c : Q → Q) : Prop := ∀ O (l : Q → PadicAlgCl p) α, IsOpenCharacteristicSubgroup O → IsZeroExtendedHom O l → l ≠ 0 → l ∘ c = α • l → ‖ι α‖ ^ 2 = q
end
def ReductionForAllFrobeniusMaps : Prop := IR.SingleIrreducibleLayer.ForallUnramifiedProfiniteMap fun k Ω _ _ _ _ _ F _ _ _ ρ => ∀ (p : ℕ) [Fact p.Prime], Algebra.trdeg k F = 1 → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) → ∃ (c : Finset k) (S : Finset Ω),
  ∀ (O : ValuationSubring k) q σ (s : RingAut Ω) (ι : PadicAlgCl p →+* ℂ) a, (c : Set k) ⊆ O → IsFrobeniusAtValuation O q σ → (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) →
    (∀ g g' : Ω ≃ₐ[F] Ω, (∀ z, g' (s z) = s (g z)) → ρ g' * a = a * ρ g) → IsWeightedFrobeniusBase ι q ρ.toMonoidHom.range a
def FX : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (S : Finset Ω), #Ω ≤ 𝔠 → ∃ (O : ValuationSubring Ω) (q : ℕ) (s : RingAut Ω) (σ : RingAut k),
  (S : Set Ω) ⊆ O ∧ IsFrobeniusAtValuation O q s ∧ IsFrobeniusAtValuation (O.comap (algebraMap k Ω)) q σ ∧ (∀ z ∈ S, s z = z) ∧ ∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)
def FibreIsPure : Prop := ForallSurfaceGroups fun p _ Y => ∀ (ι : PadicAlgCl p →+* ℂ) (q : ℕ) (B : Type) [Group B] [TopologicalSpace B] [Pf B] (J : Y.Q →ₜ* B) (c : MulAut Y.Q) (u : ℤ_[p]ˣ) a, Function.Injective J → HasMultiplier₂ c u → (u : ℤ_[p]) = q →
  (∀ y, J (c y) * a = a * J y) → IsWeightedFrobeniusBase ι q J.toMonoidHom.range a → IsPureOnAllLayers ι q c
def PureIsSemisimple : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : PadicAlgCl p →+* ℂ) (q n : ℕ) (r : ℝ) (B : Type) [Group B] [TopologicalSpace B] [Pf B] (τ : B →* Matrix (Fin n) (Fin n) ℚ_[p]) (Γ : Subgroup B) a, Continuous τ → IsWeightedFrobeniusBase ι q Γ a →
  (∀ α ∈ (τ a).charpoly.aroots (PadicAlgCl p), ‖ι α‖ = r) → HasStableComplements₄ fun g : Γ => Matrix.toLin' (τ g)
def ForAllCurveExtensions₂ (T : ∀ (p : ℕ) [Fact p.Prime] (k Ω Q E : Type) [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) [Group Q] [TopologicalSpace Q] [Group E], (Q →* E) → (E →* (Ω ≃ₐ[F] Ω)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → #k ≤ 𝔠 → MarkedSurfaceGroups.ForallProfiniteExtension k fun Ω Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → T p k Ω Q E F j π
def FrobeniusActsOnCurve : Prop := ForAllCurveExtensions₂ fun p _ k Ω Q _ _ _ _ _ _ _ _ j π => ∃ S : Finset Ω, ∀ (O : ValuationSubring Ω) q (s : RingAut Ω) (σ : RingAut k) (ι : PadicAlgCl p →+* ℂ), (S : Set Ω) ⊆ O → IsFrobeniusAtValuation O q s → (∀ z ∈ S, s z = z) →
  (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c : MulAut Q, IR.SingleIrreducibleLayer.ConjugatesActionBy j π s c ∧ IsPureOnAllLayers ι q c
def D1 : Prop := ForAllCurveExtensions₂ fun p _ k _ _ _ _ _ _ F _ _ _ j _ => Algebra.trdeg k F = 1 → ∀ O, IsOpenCharacteristicSubgroup O → IsSemisimpleOnAdditiveMaps ℚ_[p] {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} O
def OfD : Prop := (MarkedExtensions₂.B.AllWeightsForIrreducibleSheaves → IR.SingleIrreducibleLayer.CurveCaseImageFinitelyGenerated → IR.SingleIrreducibleLayer.DiscHasNoDegreePCover → ReductionForAllFrobeniusMaps) ∧ (IR.SingleIrreducibleLayer.SpecializationOfConstantField → FX) ∧ (ReductionForAllFrobeniusMaps → FibreIsPure → FrobeniusActsOnCurve) ∧ (ReductionForAllFrobeniusMaps → FX → FrobeniusActsOnCurve → PureIsSemisimple → D1) ∧ (IR.SingleIrreducibleLayer.GenericFibreSurjective → D1 → DL) ∧ (SemisimpleCaseSubPadicFields → DL → IR.IrreducibleLayersCriterion → VirtuallySolubleAction.SolubleNormalSubgroupFinite → SubPadicSemisimpleCriterion) ∧ (SemisimpleCaseFinitelyGeneratedFields → DL → FinGenFieldSemisimpleCriterion) ∧
  (SubPadicSemisimpleCriterion → FinGenFieldSemisimpleCriterion → IR.IrreducibleLayersCriterion → IR.IrreducibleLayersExample → IR.SingleIrreducibleLayer.SingleLayerCurveCriterion → IR.SingleIrreducibleLayer.PurelyTranscendentalExample → SemisimpleCriterionExamples)
end ProPGrothendieck.StableComplement
