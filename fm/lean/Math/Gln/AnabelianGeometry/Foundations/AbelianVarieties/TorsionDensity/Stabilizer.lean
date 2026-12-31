import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.TranslationStabiliser

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem hcomp {T T' T'' : ThetaVarietyData K Ω} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T''}
    (hu : u ∈ Hom k T T') (hw : w ∈ Hom k T' T'') : w.comp u ∈ Hom k T T'' := by
  intro X X'' hX
  obtain ⟨X', hX'⟩ : ∃ X' : T'.M, u (cl T X) = cl T' X' := ⟨Quotient.out (u (cl T X)), (Quotient.out_eq _).symm⟩
  have h2 : w (cl T' X') = cl T'' X'' := by rw [← hX']; exact hX
  obtain ⟨hu1, hu2⟩ := hu X X' hX'
  obtain ⟨hw1, hw2⟩ := hw X' X'' h2
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · simp only [AddMonoidHom.comp_apply]; rw [hu1 σ hσ, hw1 σ hσ]
  · simp only [AddMonoidHom.comp_apply]; rw [hu2 s hs, hw2 s hs]

def stabiliserAddSubgroup {T : ThetaVarietyData K Ω} (W : Set (ThetaQuotientGroup T)) : AddSubgroup (ThetaQuotientGroup T) where
  carrier := Sbw W
  zero_mem' := fun y => by simp
  add_mem' := by
    intro a b ha hb y
    have h1 := hb (y + a)
    have h2 := ha y
    rw [← add_assoc]; exact h1.trans h2
  neg_mem' := by
    intro a ha y
    have h1 := ha (y + -a)
    simp only [neg_add_cancel_right] at h1
    exact h1.symm

theorem stabiliserAddSubgroup_coe {T : ThetaVarietyData K Ω} (W : Set (ThetaQuotientGroup T)) : ((stabiliserAddSubgroup W : AddSubgroup (ThetaQuotientGroup T)) : Set (ThetaQuotientGroup T)) = Sbw W := rfl

theorem eq_univ_of_stabilizer_eq_univ {T : ThetaVarietyData K Ω} {W : Set (ThetaQuotientGroup T)} (hne : W.Nonempty) (h : Sbw W = Set.univ) :
    W = Set.univ := by
  obtain ⟨w₀, hw₀⟩ := hne
  ext y
  simp only [Set.mem_univ, iff_true]
  have ht : y - w₀ ∈ Sbw W := by rw [h]; trivial
  have := (ht w₀).2 hw₀
  simpa using this

end PadicSections.G.TranslationStabiliser
