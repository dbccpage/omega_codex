import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SectionStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace LiftFamilyAction

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} (C : KCurve Om F f) {p : ℕ}

def Keep (s : S3M Om F E p ≃+* S3M Om F E p) : Prop :=
  ∀ a : F, ∃ b : F, s (algebraMap F (S3M Om F E p) a) = algebraMap F (S3M Om F E p) b

variable {C}

theorem lifts_symm {τ : Om ≃+* Om} {s : S3M Om F E p ≃+* S3M Om F E p}
    (h : S3Lifts C p τ s) : S3Lifts C p τ.symm s.symm := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [RingEquiv.symm_apply_eq, h.1, RingEquiv.apply_symm_apply]
  · rw [RingEquiv.symm_apply_eq, h.2.1]
  · rw [RingEquiv.symm_apply_eq, h.2.2]

theorem keep {τ : Om ≃+* Om} {s : S3M Om F E p ≃+* S3M Om F E p}
    (h : S3Lifts C p τ s) : Keep s := by
  intro a
  let K : Subfield F :=
    ((algebraMap F (S3M Om F E p)).fieldRange).comap (s.toRingHom.comp (algebraMap F (S3M Om F E p)))
  have hK : ∀ z : F, z ∈ K ↔ ∃ b : F, s (algebraMap F (S3M Om F E p) z) = algebraMap F (S3M Om F E p) b := by
    intro z
    simp only [K, Subfield.mem_comap, RingHom.mem_fieldRange, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  let K' : IntermediateField Om F := K.toIntermediateField (fun c => (hK _).2 ⟨_, h.1 c⟩)
  have hle : IntermediateField.adjoin Om ({C.x, C.y} : Set F) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact (hK _).2 ⟨_, h.2.1⟩
    · exact (hK _).2 ⟨_, h.2.2⟩
  rw [C.gen] at hle
  exact (hK a).1 (hle (IntermediateField.mem_top (x := a)))

theorem agree {τ : Om ≃+* Om} {s t : S3M Om F E p ≃+* S3M Om F E p}
    (hs : S3Lifts C p τ s) (ht : S3Lifts C p τ t) (a : F) :
    s (algebraMap F (S3M Om F E p) a) = t (algebraMap F (S3M Om F E p) a) := by
  let K : Subfield F := (s.toRingHom.comp (algebraMap F (S3M Om F E p))).eqLocusField
    (t.toRingHom.comp (algebraMap F (S3M Om F E p)))
  have hK : ∀ z : F, z ∈ K ↔ s (algebraMap F (S3M Om F E p) z) = t (algebraMap F (S3M Om F E p) z) :=
    fun z => Iff.rfl
  let K' : IntermediateField Om F := K.toIntermediateField (fun c => (hK _).2 (by rw [hs.1, ht.1]))
  have hle : IntermediateField.adjoin Om ({C.x, C.y} : Set F) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact (hK _).2 (by rw [hs.2.1, ht.2.1])
    · exact (hK _).2 (by rw [hs.2.2, ht.2.2])
  rw [C.gen] at hle
  exact (hK a).1 (hle (IntermediateField.mem_top (x := a)))

end LiftFamilyAction
end K
end PadicSections

end
