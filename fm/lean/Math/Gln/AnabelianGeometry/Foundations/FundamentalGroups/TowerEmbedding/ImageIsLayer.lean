import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.UnramifiedImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField Module

theorem fieldRange_unramifiedOff_finrank_eq_pow (hUnr : TrivialInertiaIffUnramified) {k R L Eb A : Type} [Field k] [Field R] [Field L]
    [Field Eb] [Field A] [Algebra k L] [Algebra R L] [Algebra L Eb] [Algebra R Eb]
    [IsScalarTower R L Eb] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
    (hk : IsAlgClosed k) (hL : IsFunField k L) (l : ℕ) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hRk : ∀ r : R, ∃ c : k, algebraMap R L r = algebraMap k L c)
    (T : Set (HPlace R L)) (S : Set (HPlace k L)) (hTS : ∀ V ∈ T, ∃ V' ∈ S, V'.1 = V.1)
    [FiniteDimensional L Eb] [IsGalois L Eb] (a : ℕ) (hrank : finrank L Eb = l ^ a)
    (hu : IsUnramifiedOffPlaces T Eb) (j : Eb →ₐ[L] A) :
    FiniteDimensional L j.fieldRange ∧ IsGalois L j.fieldRange ∧
      finrank L j.fieldRange = l ^ a ∧ twUnramOff k L A S j.fieldRange := by
  let e : Eb ≃ₐ[L] j.fieldRange := AlgEquiv.ofInjectiveField j
  have hfd : FiniteDimensional L j.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hgal : IsGalois L j.fieldRange := IsGalois.of_algEquiv e
  have hr : finrank L j.fieldRange = l ^ a := by
    rw [← e.toLinearEquiv.finrank_eq]; exact hrank
  exact ⟨hfd, hgal, hr, (hUnr k L A l hk hL hl hlk S j.fieldRange hfd hgal ⟨a, hr⟩).2
    (isUnramifiedOffPlaces_fieldRange hRk T S hTS j hu)⟩

end G
end PadicSections
