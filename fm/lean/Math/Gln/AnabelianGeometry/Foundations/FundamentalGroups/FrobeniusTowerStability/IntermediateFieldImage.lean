import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.InducedAutomorphism

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def IntermediateFieldImageRingAut (T' : IntermediateField L A) (e : T' ≃+* T') (E : IntermediateField L A)
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') :
    IntermediateField L A :=
  ((E.toSubfield.comap T'.val.toRingHom).map (T'.val.toRingHom.comp e.toRingHom)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := he2 c
      refine ⟨algebraMap L T' c', ?_, ?_⟩
      · show algebraMap L A c' ∈ E
        exact E.algebraMap_mem c'
      · have : e (algebraMap L T' c') = algebraMap L T' c := by rw [← hc']; simp
        show ((e (algebraMap L T' c') : T') : A) = algebraMap L A c
        rw [this]; rfl)

theorem mem_intermediateFieldImageRingAut_iff (T' : IntermediateField L A) (e : T' ≃+* T')
    (E : IntermediateField L A)
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') (b : A) :
    b ∈ IntermediateFieldImageRingAut T' e E he2 ↔ ∃ y : T', (y : A) ∈ E ∧ ((e y : T') : A) = b :=
  Iff.rfl

theorem intermediateFieldImageRingAut_le (T' : IntermediateField L A) (e : T' ≃+* T')
    (E : IntermediateField L A)
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') :
    IntermediateFieldImageRingAut T' e E he2 ≤ T' := by
  intro b hb
  obtain ⟨y, -, rfl⟩ := (mem_intermediateFieldImageRingAut_iff T' e E he2 b).1 hb
  exact (e y).2

def IntermediateFieldImageRingEquiv (T' : IntermediateField L A) (e : T' ≃+* T') (E : IntermediateField L A)
    (hE : E ≤ T')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') :
    E ≃+* IntermediateFieldImageRingAut T' e E he2 where
  toFun a := ⟨((e ⟨a, hE a.2⟩ : T') : A), ⟨⟨a, hE a.2⟩, a.2, rfl⟩⟩
  invFun b := ⟨((e.symm ⟨b, intermediateFieldImageRingAut_le T' e E he2 b.2⟩ : T') : A), by
    obtain ⟨y, hy, hyb⟩ := (mem_intermediateFieldImageRingAut_iff T' e E he2 b).1 b.2
    have : (⟨(b : A), intermediateFieldImageRingAut_le T' e E he2 b.2⟩ : T') = e y := Subtype.ext hyb.symm
    rw [this, RingEquiv.symm_apply_apply]; exact hy⟩
  left_inv a := by
    apply Subtype.ext
    show ((e.symm (e ⟨a, hE a.2⟩) : T') : A) = a
    rw [RingEquiv.symm_apply_apply]
  right_inv b := by
    apply Subtype.ext
    show ((e (e.symm ⟨b, intermediateFieldImageRingAut_le T' e E he2 b.2⟩) : T') : A) = b
    rw [RingEquiv.apply_symm_apply]
  map_mul' a b := by
    apply Subtype.ext
    show ((e (⟨a, hE a.2⟩ * ⟨b, hE b.2⟩) : T') : A) = _
    rw [map_mul]; rfl
  map_add' a b := by
    apply Subtype.ext
    show ((e (⟨a, hE a.2⟩ + ⟨b, hE b.2⟩) : T') : A) = _
    rw [map_add]; rfl

theorem intermediateFieldImageRingEquiv_coe (T' : IntermediateField L A) (e : T' ≃+* T')
    (E : IntermediateField L A) (hE : E ≤ T')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') (a : E) :
    ((IntermediateFieldImageRingEquiv T' e E hE he2 a : IntermediateFieldImageRingAut T' e E he2) : A) =
      ((e ⟨a, hE a.2⟩ : T') : A) := rfl

theorem intermediateFieldImageRingEquiv_alg (T' : IntermediateField L A) (e : T' ≃+* T')
    (E : IntermediateField L A) (hE : E ≤ T')
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L T' a) = algebraMap L T' a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L T' a) = algebraMap L T' a') (a : L) :
    IntermediateFieldImageRingEquiv T' e E hE he2 (algebraMap L E a) =
      algebraMap L (IntermediateFieldImageRingAut T' e E he2) (InducedBaseRingAut e he1 he2 a) := by
  apply Subtype.ext
  rw [intermediateFieldImageRingEquiv_coe]
  have h1 : (⟨((algebraMap L E a : E) : A), hE (algebraMap L E a).2⟩ : T') = algebraMap L T' a := rfl
  rw [h1, inducedBaseRingAut_spec e he1 he2 a]
  rfl

end G
end PadicSections
