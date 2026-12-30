import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.UnitRootFactor

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

def ScG : Prop := FunctionFieldLFunctionRoots₂.ForAllCharacterPlaceData fun p O _ _ ka K _ _ _ ψ S => ∀ (l : ℕ) [Fact l.Prime] (R : Subring (EllAdicAlgClosure l)) (e : R →+* O) (t : B.HPlace ka K → R), l ≠ p → 3 ≤ S.card → S.card < Nat.card ka →
  (∀ x ∈ S, x.deg = 1) → (∃ x ∉ S, x.deg = 1) → Function.Injective e → (∃ ψ₀ : AddChar ka R, ∀ c, e (ψ₀ c) = ψ c) → FunctionFieldLFunctionRoots₂.IsNondegenerateTraceFamily p S (fun x => (t x : EllAdicAlgClosure l)) →
  (∃ x ∉ S, ¬ (Nat.card ka : O) ^ x.deg ∣ e (t x) ^ 10) → {x | x ∉ S ∧ (Nat.card ka : O) ^ (2 * x.deg) ∣ e (t x) ^ 5}.Finite
def ScX : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → FunctionFieldLFunctionRoots₂.IsIrreducibleOnOpenSubgroups p l X V →
  (∃ w g n, Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ tr l V g ^ 10 / (p : EllAdicAlgClosure l) ^ n ∉ 𝒪) →
  {v : ValuationSubring X.F | ∃ w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ tr l V g ^ 5 / (p : EllAdicAlgClosure l) ^ (2 * n) ∈ 𝒪}.Finite
def ScXOf : Prop := FunctionFieldLFunctionRoots₂.Cov3 → FunctionFieldLFunctionRoots₂.ConstantExtensionSettingExists → FunctionFieldLFunctionRoots₂.AbN → FunctionFieldLFunctionRoots₂.EisensteinEmbeddingExists → ScG → ScX

end FrobeniusSlopes
end G
end PadicSections
