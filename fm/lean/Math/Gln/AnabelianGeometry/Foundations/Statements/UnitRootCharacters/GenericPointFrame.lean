import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.FrobeniusExtension
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.UnramifiedGeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L κ F : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
  (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m) (M : FrobeniusShiftedData k L κ F D.n T.m)
def IsLevelDivisorClass (u : ValuationSubring F) (rp : B.HPlace κ F → B.HPlace k L) (ϖ : κ) (E : B.HDiv κ F) : Prop := ∃ (f : B.HPlace k L → u) (E' : B.HDiv κ F), (Function.support f).Finite ∧
  (∀ x, E' x = dvF κ (1 + algebraMap κ F ϖ * f (rp x)) x) ∧ E - E' ∈ B.Prin κ F
def FrobeniusShiftedData.Fr (p b : ℕ) (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) (rp : B.HPlace κ F → B.HPlace k L) (ε : κ) (V₀ : Fin T.g.toNat → B.HPlace k L) : Prop :=
  (B.IsFunField κ F ∧ (∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) ∧
  Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ ∧ (∀ f, M.φ (algebraMap L F f) = algebraMap L F (c.φ f)) ∧ (∀ x, (M.fr x).1 = x.1.comap (M.φ : F →+* F)) ∧
  (∀ x, (M.up x).1.comap (algebraMap L F) = x.1)) ∧ Algebra.trdeg k κ = 1 ∧ IsConstantReduction w u rd rp ∧
  (∀ f, algebraMap L F f ∈ M.θ.1 ∧ (vl M.θ (algebraMap L F f) ∈ w ↔ f ∈ D.z.1)) ∧ ε ^ p ^ b = vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K)) ∧ Function.Injective V₀ ∧
  Module.finrank k (B.LSp (∑ i, Finsupp.single (V₀ i) 1 : B.HDiv k L)) = 1 ∧ ∀ i x, c.bl x = c.bl (V₀ i) → x ≠ D.z ∧ x ≠ D.a₀ ∧ D.E x = 0 ∧ ∀ a, D.ξ (some a) x = 0
def FrobeniusShiftedData.GenericPointClassCondition (w : ValuationSubring κ) (u : ValuationSubring F) (rp : B.HPlace κ F → B.HPlace k L) (ε : κ) (V₀ : Fin T.g.toNat → B.HPlace k L) : Prop := ∃ (v : Fin T.g.toNat → B.HPlace κ F) (h : u),
  M.c = ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (M.up (V₀ i)) 1) ∧ (∀ i, rp (v i) = V₀ i ∧ ∀ π, B.IsUnif (V₀ i) π → w.valuation (vl (v i) (algebraMap L F π)) ≤ w.valuation ε) ∧
  M.r = 1 + algebraMap κ F ε * h ∧ (∀ x, dvF κ M.r x = (Finsupp.single M.θ 1 - Finsupp.single (M.up D.z) 1 + M.c : B.HDiv κ F) x - Nat.card ka * M.c (M.fr x))
def FrobeniusShiftedData.HasUniqueRepartitionCoordinates : Prop :=
  (∀ η ∈ PadicSections.K.RepartitionSpace κ F, ∃! y : Fin D.n → κ, ∃ f, η - PadicSections.K.PrincipalRepartition κ f - ∑ a, y a • FrobeniusShiftedData.xi T D M (some a) ∈ PadicSections.K.RrA (FrobeniusShiftedData.MovedDivisor T D M)) ∧
  ∀ a i, (fun x => M.φ (FrobeniusShiftedData.xi T D M a (M.fr x)) * i.elim 1 (fun i => FrobeniusShiftedData.j (L := L) (T.e i)) / (algebraMap L F D.g₀ * M.r)) - PadicSections.K.PrincipalRepartition κ (M.Γ a i) -
    ∑ b, M.A a i b • FrobeniusShiftedData.xi T D M (some b) ∈ PadicSections.K.RrA (FrobeniusShiftedData.MovedDivisor T D M)
end
def Qb : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L) rp (up : B.HPlace k L → B.HPlace κ F) (ϖ : κ) (g n : ℕ) (V₀ : Fin g → B.HPlace k L) (E : B.HDiv κ F),
  IsConstantReduction w u rd rp → w.valuation ϖ < 1 → (∀ y, (up y).1.comap (algebraMap L F) = y.1) → B.IsGenus k L g → Function.Injective V₀ → Module.finrank k (B.LSp (∑ i, Finsupp.single (V₀ i) 1 : B.HDiv k L)) = 1 →
  (n : k) ≠ 0 → Finsupp.mapDomain rp E ∈ B.Prin k L → IsLevelDivisorClass u rp ϖ (n • E) → ∃ v : Fin g → B.HPlace κ F, E - ∑ i, (Finsupp.single (v i) 1 - Finsupp.single (up (V₀ i)) 1) ∈ B.Prin κ F ∧
    IsLevelDivisorClass u rp ϖ E ∧ ∀ i, rp (v i) = V₀ i ∧ ∀ π, B.IsUnif (V₀ i) π → w.valuation (vl (v i) (algebraMap L F π)) ≤ w.valuation ϖ
def GenericFrameFirstProperty : Prop := ForAllDualData fun p b _ _ k L _ _ _ _ _ _ _ _ T c D => ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (M : FrobeniusShiftedData k L κ F D.n T.m) w u rd rp (ε : κ) (V₀ : Fin T.g.toNat → B.HPlace k L),
  FrobeniusShiftedData.Fr T c D M p b w u rd rp ε V₀ → ∃ r c', FrobeniusShiftedData.GenericPointClassCondition T D {M with r := r, c := c'} w u rp ε V₀
def GenericFrameSecondProperty : Prop := ForAllDualData fun p b _ _ k L _ _ _ _ _ _ _ _ T c D => ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (M : FrobeniusShiftedData k L κ F D.n T.m) w u rd rp (ε : κ) (V₀ : Fin T.g.toNat → B.HPlace k L),
  FrobeniusShiftedData.Fr T c D M p b w u rd rp ε V₀ → FrobeniusShiftedData.GenericPointClassCondition T D M w u rp ε V₀ → ∃ Γ A, FrobeniusShiftedData.HasUniqueRepartitionCoordinates T D {M with Γ := Γ, A := A} ∧
    (∀ a i e, w.valuation (A a i e - algebraMap k κ (D.A a i e)) ≤ w.valuation ε) ∧ ∀ a i, u.valuation (Γ a i - algebraMap L F (D.Γ a i)) ≤ u.valuation (algebraMap κ F ε)
def GenericFrameReductionFirst : Prop := ReductionLevelClassProperty → Qb
def QcOf : Prop := ConstantReductionExists₂ → GenericConstantReduction → ReductionLevelClassProperty → J1 → PDv → Qb → GenericFrameFirstProperty
def GenericFrameReductionFinal : Prop := CzU → FEx → ConstantReductionExists₂ → FunctionFieldPlaceStatement → GenericFrameFirstProperty → GenericFrameSecondProperty → Q1v

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
