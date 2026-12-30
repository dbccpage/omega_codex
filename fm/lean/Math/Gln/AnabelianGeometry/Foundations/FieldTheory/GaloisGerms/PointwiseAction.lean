import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.IsomorphicGroups

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]
  (M : ∀ i, IntermediateField (Nb i) (Om i)) {dg : ∀ i, Om i → ℕ}
  {G : Type} (φ : ∀ i, G → (M i ≃ₐ[Nb i] M i))

def GermPointwiseAction (i : ℕ) (g : G) (a : Om i) : Om i :=
  open Classical in if h : a ∈ M i then ((φ i g ⟨a, h⟩ : M i) : Om i) else a

def GermSequenceAction (g : G) (w : ∀ i, Om i) : ∀ i, Om i := fun i => GermPointwiseAction M φ i g (w i)

theorem germSequenceAction_of (g : G) (w : ∀ i, Om i) (i : ℕ) (h : w i ∈ M i) :
    GermSequenceAction M φ g w i = ((φ i g ⟨w i, h⟩ : M i) : Om i) := by
  unfold GermSequenceAction GermPointwiseAction; rw [dif_pos h]

theorem germSequenceAction_mem (g : G) (w : ∀ i, Om i) (i : ℕ) (h : w i ∈ M i) :
    GermSequenceAction M φ g w i ∈ M i := by
  rw [germSequenceAction_of M φ g w i h]; exact (φ i g ⟨w i, h⟩).2

theorem germSequenceAction_congr (g : G) (w w' : ∀ i, Om i) (h : ∀ᶠ i in (U : Filter ℕ), w i = w' i) :
    mk U (GermSequenceAction M φ g w) = mk U (GermSequenceAction M φ g w') := by
  rw [ultraproduct_mk_eq_mk_iff]
  filter_upwards [h] with i hi
  show GermPointwiseAction M φ i g (w i) = GermPointwiseAction M φ i g (w' i)
  rw [hi]

variable {M}

def GermRepresentative (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (x : R0) : ∀ i, Om i :=
  (show (x : UP U Om) ∈ BoundedDegreeGerms (U := U) M dg from hR ▸ x.2).choose

theorem germRepresentative_spec (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (x : R0) :
    (∀ᶠ i in (U : Filter ℕ), GermRepresentative R0 hR x i ∈ M i) ∧
    (∃ C : ℕ, ∀ᶠ i in (U : Filter ℕ), dg i (GermRepresentative R0 hR x i) ≤ C) ∧
    (x : UP U Om) = mk U (GermRepresentative R0 hR x) :=
  (show (x : UP U Om) ∈ BoundedDegreeGerms (U := U) M dg from hR ▸ x.2).choose_spec

theorem pointwise_action_mem_boundedDegreeGerms (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i)) (g : G) (x : R0) :
    mk U (GermSequenceAction M φ g (GermRepresentative R0 hR x)) ∈ R0 := by
  obtain ⟨h1, ⟨C, h2⟩, _⟩ := germRepresentative_spec R0 hR x
  show _ ∈ (R0 : Set (UP U Om))
  rw [hR]
  refine ⟨_, ?_, ⟨C, ?_⟩, rfl⟩
  · filter_upwards [h1] with i hi
    exact germSequenceAction_mem M φ g _ i hi
  · filter_upwards [h1, h2, hinv] with i hi hC hv
    rw [germSequenceAction_of M φ g _ i hi, hv]; exact hC

def GermSMul (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i)) (g : G) (x : R0) : R0 :=
  ⟨mk U (GermSequenceAction M φ g (GermRepresentative R0 hR x)), pointwise_action_mem_boundedDegreeGerms φ R0 hR hinv g x⟩

theorem germSMul_spec (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i)) (g : G) (x : R0) (w : ∀ i, Om i)
    (hw : (x : UP U Om) = mk U w) :
    (GermSMul φ R0 hR hinv g x : UP U Om) = mk U (GermSequenceAction M φ g w) := by
  show mk U (GermSequenceAction M φ g (GermRepresentative R0 hR x)) = _
  apply germSequenceAction_congr
  rw [← ultraproduct_mk_eq_mk_iff, ← (germRepresentative_spec R0 hR x).2.2, hw]

end UltralimitFunctionField
end G
end PadicSections
