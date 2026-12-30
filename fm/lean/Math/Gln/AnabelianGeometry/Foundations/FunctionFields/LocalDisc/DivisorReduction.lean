import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.LocalDisc.Local
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.DiscParameters

namespace PadicSections
namespace H

open PadicSections.B PadicSections.Y

def LiesOverClosedDisc {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q} (L : KummerCoverAtZeroData C) (r : C.E)
    (Q : HPlace C.E L.FY) : Prop :=
  ∃ P : HPlace C.E C.FZ, (∀ a : C.FZ, a ∈ P.1 ↔ algebraMap C.FZ L.FY a ∈ Q.1) ∧
    C.G.RedAt P L.W ∧ ∃ v : C.E, V.IsFunctionValueAtPlace P L.t v ∧ ‖C.io v‖ ≤ ‖C.io r‖

def DivisorReductionExists : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E),
    C.IsAdmissibleFrame₂ → L.IsAdmissibleKummerData → L.HasUniformizerConditions → β ^ (q ^ L.m') = L.f0 →
    ‖(q : ℂ_[q]) ^ L.m'‖ * (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1)) < ‖C.io L.c‖ ^ 3 →
    r ^ 2 * L.c = -2 * ((q ^ L.m' : ℕ) : C.E) * (L.ζ ^ (q ^ (L.m' - 1)) - 1) →
    ∃ (N : ℕ) (redD : HDiv C.E L.FY →+ (Fin (N + 1) → PicardZero (L_Res C) (ArtinSchreierFunctionField q (L_Res C))))
      (τ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
      q ^ L.m' = (N + 1) * q ∧
      (∀ D ∈ Prin C.E L.FY, redD D = 0) ∧
      (∀ Q : HPlace C.E L.FY, ¬ LiesOverClosedDisc L r Q → redD (Finsupp.single Q 1) = 0) ∧
      (∀ b, ∃ D : HDiv C.E L.FY, (∀ Q ∈ D.support, LiesOverClosedDisc L r Q) ∧ redD D = b) ∧
      (∀ b : L_Res C, τ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
        algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) ∧
      τ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ ∧
      (τ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ + 1 ∨ τ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ - 1) ∧
      (∀ D, redD (HDiv.push L.δ D) = L_PicShift N τ (redD D)) ∧
      ∀ (σ : ConstantPreservingAut₃ C.E L.FY) (fr : ℕ) (Φ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
        LocalDiscDef1 L r β σ fr → Φ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ → Φ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ →
        (∀ b : L_Res C, Φ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
          algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) (b ^ (q ^ fr))) →
        ∀ D, redD (HDiv.push σ D) = fun j => PicardZero.push placeDegreeAutInvariant_holds Φ (redD D j)

end H
end PadicSections
