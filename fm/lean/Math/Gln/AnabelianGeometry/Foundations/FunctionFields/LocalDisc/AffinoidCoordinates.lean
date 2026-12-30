import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.LocalDisc.DivisorReduction

namespace PadicSections
namespace H

open PadicSections.B PadicSections.Y

variable {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q}

def L4_Hyp (L : KummerCoverAtZeroData C) (r β : C.E) : Prop :=
  C.IsAdmissibleFrame₂ ∧ L.IsAdmissibleKummerData ∧ L.HasUniformizerConditions ∧ β ^ (q ^ L.m') = L.f0 ∧
  ‖(q : ℂ_[q]) ^ L.m'‖ * (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1)) < ‖C.io L.c‖ ^ 3 ∧
  r ^ 2 * L.c = -2 * ((q ^ L.m' : ℕ) : C.E) * (L.ζ ^ (q ^ (L.m' - 1)) - 1)

noncomputable def PrimitiveRootSubOne (L : KummerCoverAtZeroData C) : C.E := L.ζ ^ (q ^ (L.m' - 1)) - 1

noncomputable def L4_s (L : KummerCoverAtZeroData C) (β : C.E) (j : ℕ) : L.FY :=
  (algebraMap C.E L.FY (L.ζ ^ j / β) * L.y - 1) / algebraMap C.E L.FY (PrimitiveRootSubOne L)

noncomputable def RescaledDiscCoord (L : KummerCoverAtZeroData C) (r : C.E) : L.FY :=
  algebraMap C.FZ L.FY L.t / algebraMap C.E L.FY r

def L4_Over (L : KummerCoverAtZeroData C) (Q : HPlace C.E L.FY) (Vz : HPlace C.E C.FZ) : Prop :=
  ∀ a : C.FZ, a ∈ Vz.1 ↔ algebraMap C.FZ L.FY a ∈ Q.1

def L4_RedRel (L : KummerCoverAtZeroData C) (r β : C.E) (j : ℕ) (Q : HPlace C.E L.FY)
    [IsDomain (ArtinSchreierRing q (L_Res C))] (P : HPlace (L_Res C) (ArtinSchreierFunctionField q (L_Res C))) : Prop :=
  ∃ (a b : C.E) (ha : a ∈ (PadicComplexInt q).comap C.io) (hb : b ∈ (PadicComplexInt q).comap C.io),
    V.IsFunctionValueAtPlace Q (RescaledDiscCoord L r) a ∧ V.IsFunctionValueAtPlace Q (L4_s L β j) b ∧
    V.IsFunctionValueAtPlace P (ArtinSchreierBaseCoord q _) (IsLocalRing.residue _ ⟨a, ha⟩) ∧
    V.IsFunctionValueAtPlace P (ArtinSchreierRoot q _) (IsLocalRing.residue _ ⟨b, hb⟩)

def L4_InComp (L : KummerCoverAtZeroData C) (r β : C.E) (j : ℕ) (Q : HPlace C.E L.FY)
    [IsDomain (ArtinSchreierRing q (L_Res C))] : Prop :=
  (∃ Vz : HPlace C.E C.FZ, L4_Over L Q Vz ∧ C.G.RedAt Vz L.W) ∧
    ∃ P, L4_RedRel L r β j Q P

open Classical in
noncomputable def L4_infDiv (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] :
    B.HDiv k (ArtinSchreierFunctionField q k) :=
  if h : ∃ P : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ P.1 then Finsupp.single h.choose 1 else 0

open Classical in
noncomputable def L4_redPt (L : KummerCoverAtZeroData C) (r β : C.E) (j : ℕ) (Q : HPlace C.E L.FY)
    [IsDomain (ArtinSchreierRing q (L_Res C))] : B.HDiv (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) :=
  if h : L4_InComp L r β j Q then Finsupp.single h.2.choose 1 - L4_infDiv q (L_Res C) else 0

noncomputable def L4_redDiv (L : KummerCoverAtZeroData C) (r β : C.E) (j : ℕ) [IsDomain (ArtinSchreierRing q (L_Res C))] :
    B.HDiv C.E L.FY →+ B.HDiv (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) :=
  Finsupp.liftAddHom fun Q => zmultiplesHom _ (L4_redPt L r β j Q)

def AffinoidReductionUnique : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (j : ℕ) (Q : HPlace C.E L.FY) (P P' : HPlace (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
    L4_RedRel L r β j Q P → L4_RedRel L r β j Q P' → P = P'

def ArtinSchreierPlacesDegreeOne : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)], q ≠ 2 → ∀ P : HPlace k (ArtinSchreierFunctionField q k), P.deg = 1

def ArtinSchreierUniquePole : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)], q ≠ 2 → ∃ P : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ P.1 ∧
      ∀ P' : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ P'.1 → P' = P

def AffinoidsPairwiseDisjoint : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (j j' : ℕ) (Q : HPlace C.E L.FY), j < q ^ (L.m' - 1) → j' < q ^ (L.m' - 1) →
    L4_InComp L r β j Q → L4_InComp L r β j' Q → j = j'

def AffinoidReductionSurjective : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (j : ℕ) (P : HPlace (L_Res C) (ArtinSchreierFunctionField q (L_Res C))), j < q ^ (L.m' - 1) →
    ArtinSchreierBaseCoord q _ ∈ P.1 → ∃ Q : HPlace C.E L.FY, L4_InComp L r β j Q ∧ L4_RedRel L r β j Q P

def AffinoidsLieOverDisc : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (j : ℕ) (Q : HPlace C.E L.FY), L4_InComp L r β j Q → LiesOverClosedDisc L r Q

def PrincipalDivisorReduction : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (j : ℕ) (g : L.FY) (D : B.HDiv C.E L.FY), j < q ^ (L.m' - 1) → g ≠ 0 →
    IsDivOf C.E L.FY g D → L4_redDiv L r β j D ∈ Prin (L_Res C) (ArtinSchreierFunctionField q (L_Res C))

def DeckTransformationShiftsAffinoids : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (τ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
    (∀ b : L_Res C, τ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
      algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) →
    τ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ → τ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ + 1 →
    ∀ (Q : HPlace C.E L.FY) (P : HPlace (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
      (∀ j : ℕ, j + 1 < q ^ (L.m' - 1) →
        (L4_InComp L r β (j + 1) (HPlace.push L.δ Q) ↔ L4_InComp L r β j Q) ∧
        (L4_RedRel L r β (j + 1) (HPlace.push L.δ Q) P ↔ L4_RedRel L r β j Q P)) ∧
      (L4_InComp L r β 0 (HPlace.push L.δ Q) ↔ L4_InComp L r β (q ^ (L.m' - 1) - 1) Q) ∧
      (L4_RedRel L r β 0 (HPlace.push L.δ Q) (HPlace.push τ P) ↔
        L4_RedRel L r β (q ^ (L.m' - 1) - 1) Q P)

def SemilinearMapsKeepAffinoids : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E), L4_Hyp L r β → ∀ (σ : ConstantPreservingAut₃ C.E L.FY) (fr : ℕ) (Φ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
    LocalDiscDef1 L r β σ fr → Φ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ → Φ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ →
    (∀ b : L_Res C, Φ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
      algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) (b ^ (q ^ fr))) →
    ∀ (j : ℕ) (Q : HPlace C.E L.FY) (P : HPlace (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
      (L4_InComp L r β j (HPlace.push σ Q) ↔ L4_InComp L r β j Q) ∧
      (L4_RedRel L r β j (HPlace.push σ Q) (HPlace.push Φ P) ↔ L4_RedRel L r β j Q P)

end H
end PadicSections
