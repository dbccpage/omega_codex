import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.FamilyOfLifts
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SectionStatements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionOnDivisors

noncomputable section

open Polynomial

namespace PadicSections
namespace K


namespace InvolutionKummerRestriction

open LiftFamilyAction

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} (C : KCurve Om F f) {p : ℕ}

theorem keepOf (s : S3M Om F E p ≃+* S3M Om F E p)
    (h0 : ∀ c : Om, ∃ b : F, s (algebraMap F (S3M Om F E p) (algebraMap Om F c)) =
      algebraMap F (S3M Om F E p) b)
    (hx : ∃ b : F, s (algebraMap F (S3M Om F E p) C.x) = algebraMap F (S3M Om F E p) b)
    (hy : ∃ b : F, s (algebraMap F (S3M Om F E p) C.y) = algebraMap F (S3M Om F E p) b) :
    Keep s := by
  intro a
  let K : Subfield F :=
    ((algebraMap F (S3M Om F E p)).fieldRange).comap (s.toRingHom.comp (algebraMap F (S3M Om F E p)))
  have hK : ∀ z : F, z ∈ K ↔ ∃ b : F, s (algebraMap F (S3M Om F E p) z) = algebraMap F (S3M Om F E p) b := by
    intro z
    simp only [K, Subfield.mem_comap, RingHom.mem_fieldRange, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  let K' : IntermediateField Om F := K.toIntermediateField (fun c => (hK _).2 (h0 c))
  have hle : IntermediateField.adjoin Om ({C.x, C.y} : Set F) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact (hK _).2 hx
    · exact (hK _).2 hy
  rw [C.gen] at hle
  exact (hK a).1 (hle (IntermediateField.mem_top (x := a)))

variable {C}

def restr (s : S3M Om F E p ≃+* S3M Om F E p) (h1 : Keep s) (h2 : Keep s.symm) : F ≃+* F where
  toFun a := Classical.choose (h1 a)
  invFun a := Classical.choose (h2 a)
  left_inv a := by
    apply (algebraMap F (S3M Om F E p)).injective
    rw [← Classical.choose_spec (h2 _), ← Classical.choose_spec (h1 a), RingEquiv.symm_apply_apply]
  right_inv a := by
    apply (algebraMap F (S3M Om F E p)).injective
    rw [← Classical.choose_spec (h1 _), ← Classical.choose_spec (h2 a), RingEquiv.apply_symm_apply]
  map_mul' a b := by
    apply (algebraMap F (S3M Om F E p)).injective
    have hs : ∀ z, algebraMap F (S3M Om F E p) (Classical.choose (h1 z)) =
        s (algebraMap F (S3M Om F E p) z) := fun z => (Classical.choose_spec (h1 z)).symm
    calc _ = s (algebraMap F (S3M Om F E p) (a * b)) := hs _
      _ = s (algebraMap F (S3M Om F E p) a) * s (algebraMap F (S3M Om F E p) b) := by
          rw [map_mul, map_mul]
      _ = _ := by rw [map_mul, hs a, hs b]
  map_add' a b := by
    apply (algebraMap F (S3M Om F E p)).injective
    have hs : ∀ z, algebraMap F (S3M Om F E p) (Classical.choose (h1 z)) =
        s (algebraMap F (S3M Om F E p) z) := fun z => (Classical.choose_spec (h1 z)).symm
    calc _ = s (algebraMap F (S3M Om F E p) (a + b)) := hs _
      _ = s (algebraMap F (S3M Om F E p) a) + s (algebraMap F (S3M Om F E p) b) := by
          rw [map_add, map_add]
      _ = _ := by rw [map_add, hs a, hs b]

theorem restr_spec (s : S3M Om F E p ≃+* S3M Om F E p) (h1 : Keep s) (h2 : Keep s.symm) (a : F) :
    algebraMap F (S3M Om F E p) (restr s h1 h2 a) = s (algebraMap F (S3M Om F E p) a) :=
  (Classical.choose_spec (h1 a)).symm

end InvolutionKummerRestriction
end K
end PadicSections

end
