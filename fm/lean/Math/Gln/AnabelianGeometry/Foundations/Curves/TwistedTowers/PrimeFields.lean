import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PlacesAndDivisors
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section

namespace PadicSections.G.ModelTransportIff

open PadicSections.B PadicSections.G.DivisorTransportEquiv

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

def eb : (⊥ : Subfield F) ≃+* (⊥ : Subfield F') where
  toFun z := ⟨e z, (bot_le : (⊥ : Subfield F) ≤ (⊥ : Subfield F').comap e.toRingHom) z.2⟩
  invFun w := ⟨e.symm w, (bot_le : (⊥ : Subfield F') ≤ (⊥ : Subfield F).comap e.symm.toRingHom) w.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

include he in
theorem curve_condition_transfer_field : PadicSections.G.Mv.IsNonIsotrivial k F → PadicSections.G.Mv.IsNonIsotrivial k F' := by
  intro h J' hJ'
  have hc : Subfield.closure (Set.range (algebraMap k F) ∪ ((J'.map e.symm.toEquiv.toEmbedding : Finset F) : Set F)) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hle : Subfield.closure (Set.range (algebraMap k F') ∪ (J' : Set F')) ≤
        (Subfield.closure (Set.range (algebraMap k F) ∪
          ((J'.map e.symm.toEquiv.toEmbedding : Finset F) : Set F))).comap e.symm.toRingHom := by
      rw [Subfield.closure_le]
      rintro z (⟨c, rfl⟩ | hz)
      · apply Subfield.subset_closure
        left
        exact ⟨σ.symm c, (he_symm e σ he c).symm⟩
      · apply Subfield.subset_closure
        right
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
        exact ⟨z, hz, rfl⟩
    have := hle (by rw [hJ']; trivial : e y ∈ Subfield.closure (Set.range (algebraMap k F') ∪ (J' : Set F')))
    simpa using this
  obtain ⟨x, hx, y, hy, hxy⟩ := h _ hc
  simp only [Finset.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨x', hx', y', hy', ?_⟩
  have h2 := (algebraicIndependent_ringHom_iff_of_comp_eq (eb e) e e.injective
    (RingHom.ext fun z => rfl)).2 hxy
  convert h2 using 1
  funext i; fin_cases i <;> simp

include he in
theorem curve_condition_iff_field_change : PadicSections.G.Mv.IsNonIsotrivial k F ↔ PadicSections.G.Mv.IsNonIsotrivial k F' :=
  ⟨curve_condition_transfer_field e σ he, curve_condition_transfer_field e.symm σ.symm (he_symm e σ he)⟩

end PadicSections.G.ModelTransportIff
