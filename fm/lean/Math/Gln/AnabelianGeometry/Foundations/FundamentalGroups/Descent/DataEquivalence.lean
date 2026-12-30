import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

namespace PadicSections
namespace G
namespace SameDataEquivalence

open PadicSections.G.LabelledGroupData

variable {Q : Type} [Group Q]

private lemma map_symm_map {A B : Type} [Group A] [Group B] (e : A ≃* B) (H : Subgroup B) :
    (H.map e.symm.toMonoidHom).map e.toMonoidHom = H := by
  ext x
  simp

private lemma map_trans {A B C : Type} [Group A] [Group B] [Group C] (e : A ≃* B) (e' : B ≃* C)
    (H : Subgroup A) :
    H.map (e.trans e').toMonoidHom = (H.map e.toMonoidHom).map e'.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

private lemma keeps_refl (D : Dat Q) : Keeps D D (MulEquiv.refl D.Gp) := by
  have hm : ∀ H : Subgroup D.Gp, H.map (MulEquiv.refl D.Gp).toMonoidHom = H := fun H => by
    ext x; simp
  refine ⟨fun i H => by rw [hm], ⟨1, fun x => by simp⟩, fun i x => Iff.rfl, fun H => by rw [hm]⟩

private lemma keeps_symm {D D' : Dat Q} {e : D.Gp ≃* D'.Gp} (h : Keeps D D' e) :
    Keeps D' D e.symm := by
  obtain ⟨hs, ⟨q, hq⟩, hc, hr⟩ := h
  refine ⟨fun i H => ?_, ⟨q⁻¹, fun y => ?_⟩, fun i y => ?_, fun H => ?_⟩
  · have := hs i (H.map e.symm.toMonoidHom)
    rw [map_symm_map] at this
    exact this.symm
  · have h1 := hq (e.symm y)
    simp only [MulEquiv.apply_symm_apply] at h1
    rw [h1]; group
  · have := hc i (e.symm y)
    simp only [MulEquiv.apply_symm_apply] at this
    exact this.symm
  · have := hr (H.map e.symm.toMonoidHom)
    rw [map_symm_map] at this
    exact this.symm

private lemma keeps_trans {D D' D'' : Dat Q} {e : D.Gp ≃* D'.Gp} {e' : D'.Gp ≃* D''.Gp}
    (h : Keeps D D' e) (h' : Keeps D' D'' e') : Keeps D D'' (e.trans e') := by
  obtain ⟨hs, ⟨q, hq⟩, hc, hr⟩ := h
  obtain ⟨hs', ⟨q', hq'⟩, hc', hr'⟩ := h'
  refine ⟨fun i H => ?_, ⟨q' * q, fun x => ?_⟩, fun i x => ?_, fun H => ?_⟩
  · rw [map_trans]; exact (hs i H).trans (hs' i _)
  · simp only [MulEquiv.trans_apply]
    rw [hq', hq]; group
  · simp only [MulEquiv.trans_apply]
    exact (hc i x).trans (hc' i _)
  · rw [map_trans, hr', hr]

theorem same_equiv {Q : Type} [Group Q] {O : Type} (d : O → PadicSections.G.LabelledGroupData.Dat Q) :
    Equivalence fun o o' => PadicSections.G.LabelledGroupData.Same (d o) (d o') where
  refl _ := ⟨MulEquiv.refl _, keeps_refl _⟩
  symm := fun ⟨e, he⟩ => ⟨e.symm, keeps_symm he⟩
  trans := fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e.trans e', keeps_trans he he'⟩

end SameDataEquivalence
end G
end PadicSections
