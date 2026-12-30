import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.B PadicSections.G.ThetaVarieties

theorem functionFieldHeight_properties_of_parts (hE : HtE) (hO : HtO) (hZ : HtZ) (hL : HtL) (hP : HtP) (hI : HtI) : HeightStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y y' hy hy'
  have key : ∀ z : T.M, IsAlgebraicOverSimpleExtension k T τ z → IsHt k T τ z (ht k T τ z) := by
    intro z hz
    have hex := (hE p K k Ω hp hU h T hT τ hτ z hz).1
    unfold ht
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have eq : ∀ z : T.M, IsAlgebraicOverSimpleExtension k T τ z → ∀ x, IsHt k T τ z x → ht k T τ z = x := fun z hz x hx =>
    (hE p K k Ω hp hU h T hT τ hτ z hz).2.1 _ _ (key z hz) hx
  obtain ⟨hs, hd⟩ := hO p K k Ω hp hU h T hT τ hτ y y' hy hy'
  refine ⟨key y hy, (hE p K k Ω hp hU h T hT τ hτ y hy).2.2 _ (key y hy), ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hZ p K k Ω hp hU h T hT τ hτ y hy
    rw [← h0]; exact key y hy
  · intro hl
    exact (eq y' hy' _ (hL p K k Ω hp hU h T hT τ hτ y y' hy hy' hl _ (key y hy))).symm
  · exact hP p K k Ω hp hU h T hT τ hτ y y' hy hy' _ _ _ _ (key _ hs) (key _ hd) (key y hy) (key y' hy')
  · exact hI p K k Ω hp hU h T hT τ hτ y hy _ (key y hy)

end PadicSections.G.ZarhinThetaJacobians
