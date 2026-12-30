import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.TopologicalComparison

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniFixesLayer

open AbstractGroupFrattiniSeries FrattiniSeriesAntitone

theorem fix_of_layer {L A : Type} [Field L] [Field A] [Algebra L A] (l a j : ℕ) (hl : l.Prime)
    (K E : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E]
    (hd : Module.finrank L E = l ^ a) (hE : E ≤ K) (haj : a ≤ j) (σ : K ≃ₐ[L] K)
    (hσ : σ ∈ FrattiniFrame.frattiniSeries₂ (K ≃ₐ[L] K) l j) (x : K) (hx : (x : A) ∈ E) : σ x = x := by
  set E' : IntermediateField L K := (⊤ : IntermediateField L E).map (IntermediateField.inclusion hE)
    with hE'
  let e : E ≃ₐ[L] E' := IntermediateField.topEquiv.symm.trans
    (IntermediateField.equivMap ⊤ (IntermediateField.inclusion hE))
  have : FiniteDimensional L E' := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : IsGalois L E' := IsGalois.of_algEquiv e
  set r := AlgEquiv.restrictNormalHom (F := L) (K₁ := K) E' with hr
  have hc : Continuous r := InfiniteGalois.restrictNormalHom_continuous (k := L) (K := K) E'
  have hopen : IsOpen (r.ker : Set (K ≃ₐ[L] K)) := by
    have : (r.ker : Set (K ≃ₐ[L] K)) = r ⁻¹' {1} := by
      ext s; simp [MonoidHom.mem_ker]
    rw [this]
    exact (isOpen_discrete _).preimage hc
  have hcard : Nat.card (E' ≃ₐ[L] E') = l ^ a := by
    rw [IsGalois.card_aut_eq_finrank, ← e.toLinearEquiv.finrank_eq, hd]
  have hb := frattiniSeriesOfAbstractGroup_bot l hl a (E' ≃ₐ[L] E') hcard
  have h1 : r σ = 1 := by
    have := frattiniSeries_le_abstractFrattiniSeries l r hopen j hσ
    have h2 := frattiniSeriesOfAbstractGroup_anti (E' ≃ₐ[L] E') l haj this
    rw [hb] at h2
    exact h2
  have hxE : x ∈ E' := by
    rw [hE', IntermediateField.mem_map]
    exact ⟨⟨(x : A), hx⟩, IntermediateField.mem_top, Subtype.ext rfl⟩
  have := AlgEquiv.restrictNormal_commutes σ E' ⟨x, hxE⟩
  have h3 : σ.restrictNormal E' = 1 := h1
  rw [h3] at this
  exact this.symm

end FrattiniFixesLayer
end G
end PadicSections
