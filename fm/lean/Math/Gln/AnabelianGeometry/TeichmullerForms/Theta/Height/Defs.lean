import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Transfer

def Embedding : Type := Qbar ≃ₐ[ℚ] Qbar
deriving Group, TopologicalSpace, IsTopologicalGroup, CompactSpace, T2Space

namespace Embedding

def galois : Embedding ≃* (Qbar ≃ₐ[ℚ] Qbar) := .refl _

def hom (σ : Embedding) : Qbar →+* ℂ :=
  (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom.comp (galois σ : Qbar →+* Qbar)

instance instCoeFunForallQbarComplex : CoeFun Embedding fun _ => Qbar → ℂ := ⟨fun σ => σ.hom⟩

instance instMeasurableSpace : MeasurableSpace Embedding := borel _

instance instBorelSpace : BorelSpace Embedding := ⟨rfl⟩

instance instMeasureSpace : MeasureSpace Embedding := ⟨Measure.haarMeasure ⊤⟩

instance instIsProbabilityMeasureVolume : IsProbabilityMeasure (volume : Measure Embedding) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

instance instIsHaarMeasureVolume : (volume : Measure Embedding).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

def place (σ : Embedding) : Place := (none, galois σ)

@[simp] theorem abs_place (σ : Embedding) (a : Qbar) : σ.place.abs a = ‖σ a‖ := rfl

end Embedding

def height (a : Qbar) : ℝ := ∫ w : Place, Real.posLog (w.abs a)

def FiniteJointHeight {X : Type*} (a : X → Qbar) : Prop :=
  ∃ c : Place → ℝ, Integrable c ∧ ∀ᵐ w : Place, ∀ x, w.abs (a x) ≤ Real.exp (c w)

end MainClauses.AnabelianReciprocity.Forms.Theta
