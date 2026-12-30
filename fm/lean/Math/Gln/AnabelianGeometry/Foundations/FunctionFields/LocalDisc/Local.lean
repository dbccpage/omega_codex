import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs

namespace PadicSections
namespace H

open PadicSections.B PadicSections.Y

abbrev L_Res {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) : Type :=
  IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)

noncomputable def L_PicShift {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] (N : ℕ)
    (τ : ConstantPreservingAut₃ k Fb) : (Fin (N + 1) → PicardZero k Fb) →+ (Fin (N + 1) → PicardZero k Fb) :=
  AddMonoidHom.pi fun j =>
    if j = 0 then (PicardZero.push placeDegreeAutInvariant_holds τ).comp (Pi.evalAddMonoidHom _ (Fin.last N))
    else Pi.evalAddMonoidHom _ (j - 1)

def LocalDiscDef1 {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q} (L : KummerCoverAtZeroData C) (r β : C.E)
    (σ : ConstantPreservingAut₃ C.E L.FY) (fr : ℕ) : Prop :=
  (∀ a b : C.FZ, σ.σ (algebraMap C.FZ L.FY a) = algebraMap C.FZ L.FY b →
    (a ∈ C.G.discRing2 L.W ↔ b ∈ C.G.discRing2 L.W)) ∧
  σ.σ (algebraMap C.E L.FY β) = algebraMap C.E L.FY β ∧
  (∀ a : C.FZ, ∃ b : C.FZ, σ.σ (algebraMap C.FZ L.FY a) = algebraMap C.FZ L.FY b) ∧
  σ.σ L.y = L.y ∧ σ.σ (algebraMap C.FZ L.FY L.t) = algebraMap C.FZ L.FY L.t ∧
  σ.σ (algebraMap C.FZ L.FY L.f) = algebraMap C.FZ L.FY L.f ∧
  σ.σ (algebraMap C.E L.FY r) = algebraMap C.E L.FY r ∧
  σ.σ (algebraMap C.E L.FY L.ζ) = algebraMap C.E L.FY L.ζ ∧
  ∀ c c' : C.E, σ.σ (algebraMap C.E L.FY c) = algebraMap C.E L.FY c' →
    ‖C.io c'‖ = ‖C.io c‖ ∧ (‖C.io c‖ ≤ 1 → ‖C.io c' - C.io c ^ (q ^ fr)‖ < 1)

def L4_PicRedStmt : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (L : KummerCoverAtZeroData C) [IsAlgClosed (L_Res C)]
    [CharP (L_Res C) q] [IsDomain (ArtinSchreierRing q (L_Res C))] (r β : C.E),
    C.IsAdmissibleFrame₂ → L.IsAdmissibleKummerData → β ^ (q ^ L.m') = L.f0 →
    ‖(q : ℂ_[q]) ^ L.m'‖ * (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1)) < ‖C.io L.c‖ ^ 3 →
    r ^ 2 * L.c = -2 * ((q ^ L.m' : ℕ) : C.E) * (L.ζ ^ (q ^ (L.m' - 1)) - 1) →
    ∃ (N : ℕ) (redP : PicardZero C.E L.FY →+ (Fin (N + 1) → PicardZero (L_Res C) (ArtinSchreierFunctionField q (L_Res C))))
      (τ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
      q ^ L.m' = (N + 1) * q ∧ Function.Surjective redP ∧
      (∀ b : L_Res C, τ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
        algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) ∧
      τ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ ∧
      (τ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ + 1 ∨ τ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ - 1) ∧
      (∀ x, redP (PicardZero.push placeDegreeAutInvariant_holds L.δ x) = L_PicShift N τ (redP x)) ∧
      ∀ (σ : ConstantPreservingAut₃ C.E L.FY) (fr : ℕ) (Φ : ConstantPreservingAut₃ (L_Res C) (ArtinSchreierFunctionField q (L_Res C))),
        LocalDiscDef1 L r β σ fr → Φ.σ (ArtinSchreierRoot q _) = ArtinSchreierRoot q _ → Φ.σ (ArtinSchreierBaseCoord q _) = ArtinSchreierBaseCoord q _ →
        (∀ b : L_Res C, Φ.σ (algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) b) =
          algebraMap (L_Res C) (ArtinSchreierFunctionField q (L_Res C)) (b ^ (q ^ fr))) →
        ∀ x, redP (PicardZero.push placeDegreeAutInvariant_holds σ x) =
          fun j => PicardZero.push placeDegreeAutInvariant_holds Φ (redP x j)

end H
end PadicSections
