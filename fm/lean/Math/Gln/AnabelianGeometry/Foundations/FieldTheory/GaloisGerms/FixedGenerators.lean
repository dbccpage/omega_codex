import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Degree
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.ActionStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]
  {M : ∀ i, IntermediateField (Nb i) (Om i)} {dg : ∀ i, Om i → ℕ}

theorem generator_mem_of_eq_boundedDegreeGerms (R0 : Subfield (UP U Om)) (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    {R C : ℕ} (ys : ∀ i, Fin R → M i) (hyC : ∀ᶠ i in (U : Filter ℕ), ∀ t, dg i (ys i t : Om i) ≤ C)
    (t : Fin R) : mk U (fun i => (ys i t : Om i)) ∈ R0 := by
  show _ ∈ (R0 : Set (UP U Om))
  rw [hR]
  exact ⟨_, Filter.Eventually.of_forall fun i => (ys i t).2,
    ⟨C, by filter_upwards [hyC] with i hi; exact hi t⟩, rfl⟩

theorem eq_one_of_fixes_generator_germs (i0 : ℕ) (R0 : Subfield (UP U Om))
    (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i))
    (hφ : ∀ᶠ i in (U : Filter ℕ), ∀ g h, GaloisGroupComparisonMap (M := M) i0 i (g * h) =
      GaloisGroupComparisonMap i0 i g * GaloisGroupComparisonMap i0 i h)
    {R C : ℕ} (ys : ∀ i, Fin R → M i) (hyC : ∀ᶠ i in (U : Filter ℕ), ∀ t, dg i (ys i t : Om i) ≤ C)
    (hys : ∀ᶠ i in (U : Filter ℕ), ∀ σ : M i ≃ₐ[Nb i] M i, (∀ t, σ (ys i t) = ys i t) → σ = 1)
    (hiso : ∀ᶠ i in (U : Filter ℕ), Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0)))
    (g : M i0 ≃ₐ[Nb i0] M i0)
    (hg : ∀ t, GermSMul (GaloisGroupComparisonMap i0) R0 hR hinv g ⟨_, generator_mem_of_eq_boundedDegreeGerms R0 hR ys hyC t⟩ =
      ⟨_, generator_mem_of_eq_boundedDegreeGerms R0 hR ys hyC t⟩) : g = 1 := by
  have ht : ∀ t, ∀ᶠ i in (U : Filter ℕ),
      GermSequenceAction M (GaloisGroupComparisonMap i0) g (fun i => (ys i t : Om i)) i = (ys i t : Om i) := by
    intro t
    have := congrArg Subtype.val (hg t)
    rw [germSMul_spec _ R0 hR hinv g _ _ rfl, ultraproduct_mk_eq_mk_iff] at this
    exact this
  obtain ⟨i, hi, hs, hn⟩ := ((Filter.eventually_all.mpr ht).and (hys.and hiso)).exists
  have h1 : GaloisGroupComparisonMap i0 i g = 1 := hs _ (fun t => by
    have := hi t
    rw [germSequenceAction_of _ _ g _ i (ys i t).2] at this
    exact Subtype.ext this)
  rw [galoisGroupComparisonMap_of i0 i hn] at h1
  exact hn.some.symm.injective (h1.trans (map_one hn.some.symm).symm)

end UltralimitFunctionField
end G
end PadicSections
