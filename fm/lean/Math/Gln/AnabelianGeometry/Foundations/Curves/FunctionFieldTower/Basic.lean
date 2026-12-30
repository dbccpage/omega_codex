import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section Gen
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]

def tDiv : HDiv k F →+ ValuationDivisor₂ F := Finsupp.mapDomain.addMonoidHom (fun W : HPlace k F => W.1)

def tPl (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V) (hV : V ≠ ⊤) :
    HPlace k F := ⟨V, hk, hV⟩

theorem tDiv_injective : Function.Injective (tDiv k (F := F)) :=
  Finsupp.mapDomain_injective (fun _ _ h => Subtype.ext h)

structure AlgClosedFunctionFieldProperties : Prop where
  deg_one : ∀ W : HPlace k F, W.deg = 1
  ord : ∀ (W : HPlace k F) (f : F) (m : ℤ), f ≠ 0 →
    (HasOrderAtValuationSubring W.1 f m ↔ ∀ t : F, IsUnif W t → W.1.valuation f = W.1.valuation t ^ m)
  isPrincipalIff : ∀ D : HDiv k F, IsPrincipalValuationDivisor₂ (tDiv k D) ↔ D ∈ Prin k F
  surj : ∀ D : ValuationDivisor₂ F, D ⊤ = 0 → ∃ E : HDiv k F, tDiv k E = D
  deg : ∀ D : HDiv k F, valuationSubringDivisorDegree (tDiv k D) = D.deg

end Gen

def TGenLeaf : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) → AlgClosedFunctionFieldProperties k (F := F)

def TIsConst {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)] : Prop :=
  ∀ x : FixedFieldInfDelta H, x ∈ Set.range (algebraMap k (FixedFieldInfDelta H)) ↔ IsConstM (x : M ka K l)

def TConstLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (H : Subgroup (Gal ka K l)) (x : FixedFieldInfDelta H), x ∈ towerFieldConstants (FixedFieldInfDelta H) ↔ IsConstM (x : M ka K l)

def ConstantFieldProperties₂ : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (H : Subgroup (Gal ka K l)) (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k →
    IsAlgClosed k ∧ V.IsAlgebraicOverFiniteField k ∧ ringChar k = ringChar ka ∧
      ∀ (W : ValuationSubring (FixedFieldInfDelta H)) (c : k), algebraMap k (FixedFieldInfDelta H) c ∈ W

def TFunLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k → IsFunField k (FixedFieldInfDelta H)

def TResLeaf : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ),
    IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      (∀ V : ValuationSubring (M ka K l), restrictValuationSubring (FixedFieldInfDelta H) V = ⊤ ↔ V = ⊤) ∧
      ∀ W : ValuationSubring (FixedFieldInfDelta H), ∃ V : ValuationSubring (M ka K l), restrictValuationSubring (FixedFieldInfDelta H) V = W

structure TLeaves : Prop where
  gen : TGenLeaf
  const : TConstLeaf
  kk : ConstantFieldProperties₂
  fn : TFunLeaf
  res : TResLeaf

theorem tIsConst_towerFieldConstants (hT : TLeaves) {ka K : Type} [Field ka] [Finite ka] [Field K]
    [Algebra ka K] {l : ℕ} (H : Subgroup (Gal ka K l)) : TIsConst H (towerFieldConstants (FixedFieldInfDelta H)) := by
  intro x
  rw [← hT.const ka K l H x]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

section Tower
variable (hT : TLeaves) {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  (hK : IsFunField ka K) (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H)
  (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)] (hk : TIsConst H k)

def placeUnderValuationSubring (V : ValuationSubring (M ka K l)) (hV : V ≠ ⊤) : HPlace k (FixedFieldInfDelta H) :=
  tPl k (restrictValuationSubring (FixedFieldInfDelta H) V) ((hT.kk ka K l H k hk).2.2.2 _)
    (fun h => hV (((hT.res ka K l hK H hH).1 V).1 h))

theorem placeUnderValuationSubring_mem (V : ValuationSubring (M ka K l)) (hV : V ≠ ⊤) (x : FixedFieldInfDelta H) :
    (x : M ka K l) ∈ V ↔ x ∈ (placeUnderValuationSubring hT hK H hH k hk V hV).1 := Iff.rfl

theorem placeUnderValuationSubring_surj (W : HPlace k (FixedFieldInfDelta H)) :
    ∃ (V : ValuationSubring (M ka K l)) (hV : V ≠ ⊤), placeUnderValuationSubring hT hK H hH k hk V hV = W := by
  obtain ⟨V, hV⟩ := (hT.res ka K l hK H hH).2 W.1
  have hVt : V ≠ ⊤ := fun h => W.2.2 (hV ▸ ((hT.res ka K l hK H hH).1 V).2 h)
  exact ⟨V, hVt, Subtype.ext hV⟩

include hT hK hH hk in
theorem tGen_fix : AlgClosedFunctionFieldProperties k (F := FixedFieldInfDelta H) :=
  hT.gen _ _ (hT.kk ka K l H k hk).1 (hT.fn ka K l hK H hH k hk) (hT.kk ka K l H k hk).2.2.2

end Tower

end G
end PadicSections

end
