import Gln.GaussianModel.AllRanks.ModeratePlaces.BoundedFamilyField
import Gln.GaussianModel.AllRanks.ModeratePlaces.MeasurableLaws
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter MeasureTheory
open GaussianFoundations.Laurent (lin toOp)
open QuaternionForms (VField v rks)
open scoped ENNReal

variable {Ω : Lin} [Tensor Ω] {k F B : SubField Ω} {β I : Type} [Countable I]

variable (B) in
structure ValuedPoint where
  Field : Type
  [valued : VField Field]
  point : PPoint B (lin Field)

attribute [instance] ValuedPoint.valued

protected def ValuedPoint.Finite (x : ValuedPoint B) (f : Ω.Map Unit Unit) : Prop := B f.graph ∧ ∃ b, x.point f.graph = (toOp x.Field b).graph

open Classical in
def ValuedPoint.val (x : ValuedPoint B) (f : Ω.Map Unit Unit) : x.Field := if h : x.Finite f then h.2.choose else 0

theorem ValuedPoint.Finite.eq {x : ValuedPoint B} {f} (h : x.Finite f) : x.point f.graph = (toOp x.Field (x.val f)).graph := by
  simpa only [val, h, dite_true] using h.2.choose_spec

structure ModeratePlaces (h : β → Height k F) (𝒰 : Ultrafilter I) where
  Index : Type
  [space : MeasurableSpace Index]
  μ : Measure Index
  [prob : IsProbabilityMeasure μ]
  place : Index → ValuedPoint (bounded h 𝒰)
  le : k ≤ F
  packings : k.HasPackings
  swaps : k.Swaps F
  const (x) {f : (FieldUltrapower 𝒰 Ω).Map Unit Unit} : k.upow 𝒰 f.graph → (place x).Finite f ∧ 0 ≤ v ((place x).val f)
  ae_sup {ι : Type} [Finite ι] {X Y : (FieldUltrapower 𝒰 Ω).Sub ι} : bounded h 𝒰 X → bounded h 𝒰 Y →
    ∀ᵐ x ∂μ, (place x).point (X ⊔ Y) = (place x).point X ⊔ (place x).point Y
  measurable (f s) : Measurable fun x => rks s ((place x).val f)
  mod {ε : ℝ} : 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ f s, USize h 𝒰 (Lin.Map.graph f) s δ → ∫⁻ x, trimPole ε ((place x).val f) ∂μ ≤ .ofReal (C * s)
  mean : ∃ C > 0, ∀ f s, USize h 𝒰 (Lin.Map.graph f) s 0 → ∫⁻ x, QuaternionForms.pole ((place x).val f) ∂μ ≤ .ofReal (C * s)

attribute [instance] ModeratePlaces.space ModeratePlaces.prob

def ultralimitAuto (𝒰 : Ultrafilter I) (a : I → Auto Ω) : (FieldUltrapower 𝒰 Ω).Map Unit Unit := ultralimitMap 𝒰 fun i => (a i).1

def ModeratePlaces.order {h : β → Height k F} {𝒰 : Ultrafilter I} (S : ModeratePlaces h 𝒰) (X : I → InvertibleMatrixClass Ω) (x : S.Index) : ℝ :=
  QuaternionForms.mean ((S.place x).val (ultralimitAuto 𝒰 fun i => (X i).rep))

end Grand
