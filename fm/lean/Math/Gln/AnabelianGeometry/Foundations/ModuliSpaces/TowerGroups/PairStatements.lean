import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.BaseChange
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.Sequences
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR CurveSequenceGaloisGroups
noncomputable section
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) {ι : Type} (y : ValuationSubring K → ι → kF (K := K) p)
def DatumMatchesGenerators (D : HE.Datum K) (y₀ : ι → D.Om) : Prop := D.PL = {u | HE.below u ∉ Β.S₀} ∧ D.Omm 0 = Subfield.closure (Set.range y₀) ∧
  (∀ (s : HE.GK K) i, s • y₀ i = y₀ i) ∧ ∀ i m, y₀ i ∈ D.R m → ∃ S : Set (ValuationSubring K), S.Finite ∧
    ∀ v ∉ S, ∀ σ : HE.GK K, D.ev m (HE.act σ (Β.up v)) (y₀ i) = σ (y v i)
def ForAllBaseData (P : ∀ (p l : ℕ) (K : Type) [Field K] (_ : BadPlacesBaseData p K) (ι : Type) (_ : ValuationSubring K → ι → kF (K := K) p), Prop) : Prop :=
  ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    IsFunField ka K → ∀ (Β : BadPlacesBaseData p K) (ι : Type) [Finite ι] y, Β.IsValidBase l → Rat Β y → P p l K Β ι y
def RootClauseOfSetClause : Prop := ForAllBaseData fun _ l _ _ Β _ y => SymbolSetClause Β y l → MonicRootNormClause Β y l
def E7 : Prop := ForAllBaseData fun p l _ _ Β _ y => MonicRootNormClause Β y l → ∃ D j y₀, HE.DensityEvaluationRootConditions p l D ∧ Cyc l D j ∧ DatumMatchesGenerators Β y D y₀
def E8 : Prop := ForAllBaseData fun p l K _ Β _ y => ∀ D j y₀, HE.DensityEvaluationRootConditions p l D → Cyc l D j → DatumMatchesGenerators Β y D y₀ → ∀ g z, IsFrobeniusClusterPoint p D j g z →
  ∃ (U : Ultrafilter ℕ) (v : ℕ → _) (s : ℕ → _) (a : ℕ → ℕ) (h : ℕ → HE.GK K) (J : K1 D →+* UltralimitFunctionField.UP U fun _ => kF (K := K) p),
    (U : Filter ℕ) ≤ Filter.cofinite ∧ (∀ i, Β.IsFrobeniusAtConjugate (v i) (s i) (a i) (h i)) ∧ Filter.Tendsto h Filter.atTop (nhds g) ∧
    (∀ c, J (j (y₀ c)) = UltralimitFunctionField.mk U fun i => y (v i) c) ∧
    ∀ c f, J c = UltralimitFunctionField.mk U f → J (z c) = UltralimitFunctionField.mk U fun i => f i ^ p ^ (Β.dg (v i) * a i)
def HasFrobeniusPartnerPoint (p : ℕ) (D : HE.Datum K) (j : D.Om →+* K1 D) : Prop := ∃ RR pi, IsEquivariantLocalSpecialization D RR pi ∧ ∀ s, s ≠ ⊤ →
  ∃ h m z O, HE.Fr p h s m ∧ IsFrobeniusClusterPoint p D j h z ∧ HE.Fr p z O m ∧ ∀ c, j c ∈ O ↔ ∃ hc : c ∈ RR, pi ⟨c, hc⟩ ∈ s
def FixedConstantsPlaceStatement : Prop := CurveSequenceGaloisGroups.ForAllReconstructionData fun _ _ K _ D j => (∀ (s : HE.GK K), ∀ c ∈ D.Omm 0, s • c = c) → ∀ RR pi, IsEquivariantLocalSpecialization D RR pi →
  (∀ O O' : ValuationSubring (K1 D), O.comap j = O'.comap j → ∃ w : GLa D, (∀ c, w (j c) = j c) ∧ ∀ c, w c ∈ O' ↔ c ∈ O) ∧
  ∃ (O : ValuationSubring (K1 D)) (pt : O →+* HE.Cl K), IsLocalHom pt ∧ (∀ c, j c ∈ O ↔ c ∈ RR) ∧
    (∀ c h h', pt ⟨j c, h⟩ = pi ⟨c, h'⟩) ∧ ∀ s : HE.GK K, ∃ t : GLa D, (∀ c, t (j c) = j (s • c)) ∧ (∀ c, t c ∈ O ↔ c ∈ O) ∧
      ∀ c h h', pt ⟨t c, h'⟩ = s (pt ⟨c, h⟩)
def FrobeniusPointOfConstantElements : Prop := CurveSequenceGaloisGroups.ForAllReconstructionData fun p _ _ _ D j => ∀ io, HE.IsEquivariantConstantEmbedding p D io → AllElementsConstant p D → HasFrobeniusPartnerPoint p D j
variable {n : ℕ} (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
def GenericCurveRepresentationCondition (l : ℕ) (D : HE.Datum K) (j : D.Om →+* K1 D) (X₁ : Cu (K1 D) n) : Prop := ∀ τ : TestDatum l n, τ.b = 0 → τ.r = 0 →
  ∃ (m : ℕ) (ρ : HE.GK K →* Matrix.GeneralLinearGroup (Fin m) ℂ), IsOpen (ρ.ker : Set (HE.GK K)) ∧
    (∀ v s a g, Β.IsFrobeniusAtConjugate v s a g → (ρ g).val.trace = cnt (X v) τ 1 (ph v ^ a)) ∧
    ∀ g (z : GLa D) ψ, IsFrobeniusClusterPoint p D j g z → X₁.FixesLabelledPlacesOver ψ z → (ρ g).val.trace = cnt X₁ τ 1 ψ
def E9 : Prop := ForAllCurveSystems (fun _ _ => True) fun p l g _ _ _ Β X ph _ y => A0 Β X ph l → ∀ D j y₀, HE.DensityEvaluationRootConditions p l D → Cyc l D j →
  DatumMatchesGenerators Β y D y₀ → ∃ X₁ x₁, InRigidRange g X₁ ∧ X₁.IsCanonicalBasis g x₁ (j ∘ y₀) ∧ GenericCurveRepresentationCondition Β X ph l D j X₁
def TowerPairFirstStatement : Prop := ForAllCurveSystems (fun _ _ => True) fun p l g _ _ _ Β X ph _ y => ∀ D j y₀ X₁ x₁, HE.DensityEvaluationRootConditions p l D → Cyc l D j → DatumMatchesGenerators Β y D y₀ →
  InRigidRange g X₁ → X₁.IsCanonicalBasis g x₁ (j ∘ y₀) → GenericCurveRepresentationCondition Β X ph l D j X₁ → HasFrobeniusPartnerPoint p D j → ExistsReducingCurve Β X ph l g
def TowerPairSecondStatement : Prop := ForAllCurveSystems (fun _ _ => True) fun p l g _ _ _ Β X ph _ y => ∀ D j y₀ X₁ x₁, HE.DensityEvaluationRootConditions p l D → Cyc l D j → DatumMatchesGenerators Β y D y₀ →
  InRigidRange g X₁ → X₁.IsCanonicalBasis g x₁ (j ∘ y₀) → GenericCurveRepresentationCondition Β X ph l D j X₁ → FiniteKummerCharsDetectProL p l D j → AllElementsConstant p D
def CGp : Prop := CurveSequenceGaloisGroups.ForAllReconstructionData fun p l _ _ D _ => IsPrimeWithSmallestOtherPrime p l → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
  ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t

end
end LabelledCurveModuli
end G
end PadicSections
