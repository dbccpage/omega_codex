import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Faithfulness

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]
  {M : ∀ i, IntermediateField (Nb i) (Om i)} {dg : ∀ i, Om i → ℕ}

theorem germ_action_fixedField (i0 : ℕ) [Finite (M i0 ≃ₐ[Nb i0] M i0)] (R0 F0 : Subfield (UP U Om))
    (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i))
    (hφ : ∀ᶠ i in (U : Filter ℕ), ∀ g h, GaloisGroupComparisonMap (M := M) i0 i (g * h) =
      GaloisGroupComparisonMap i0 i g * GaloisGroupComparisonMap i0 i h)
    (hG : ∀ᶠ i in (U : Filter ℕ), FiniteDimensional (Nb i) (M i) ∧ IsGalois (Nb i) (M i))
    (hiso : ∀ᶠ i in (U : Filter ℕ), Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0)))
    (hF1 : ∀ x ∈ F0, ∃ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ (⊥ : IntermediateField (Nb i) (Om i))) ∧
      x = mk U w)
    (hF2 : ∀ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ (⊥ : IntermediateField (Nb i) (Om i))) →
      mk U w ∈ R0 → mk U w ∈ F0) (x : R0) :
    letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
    x ∈ FixedPoints.subfield (M i0 ≃ₐ[Nb i0] M i0) R0 ↔ (x : UP U Om) ∈ F0 := by
  letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
  constructor
  · intro hx
    obtain ⟨h1, _, hxw⟩ := germRepresentative_spec R0 hR x
    have hfix : ∀ g : M i0 ≃ₐ[Nb i0] M i0, ∀ᶠ i in (U : Filter ℕ),
        GermSequenceAction M (GaloisGroupComparisonMap i0) g (GermRepresentative R0 hR x) i = GermRepresentative R0 hR x i := by
      intro g
      have h2 : g • x = x := hx g
      have := congrArg Subtype.val h2
      change (GermSMul (GaloisGroupComparisonMap i0) R0 hR hinv g x : UP U Om) = x at this
      rw [germSMul_spec _ R0 hR hinv g x _ hxw] at this
      rw [← ultraproduct_mk_eq_mk_iff, this, hxw]
    have hall := Filter.eventually_all.mpr hfix
    rw [hxw]
    apply hF2 _ _ (hxw ▸ x.2)
    filter_upwards [hall, h1, hiso, hG] with i ha hi hn hfg
    obtain ⟨hfd, hgal⟩ := hfg
    have hb : (⟨GermRepresentative R0 hR x i, hi⟩ : M i) ∈ (⊥ : IntermediateField (Nb i) (M i)) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      obtain ⟨g, rfl⟩ : ∃ g, GaloisGroupComparisonMap i0 i g = σ := by
        rw [galoisGroupComparisonMap_of i0 i hn]; exact hn.some.symm.surjective σ
      have := ha g
      rw [germSequenceAction_of _ _ g _ i hi] at this
      exact Subtype.ext this
    obtain ⟨n, hn'⟩ := IntermediateField.mem_bot.mp hb
    exact IntermediateField.mem_bot.mpr ⟨n, congrArg Subtype.val hn'⟩
  · intro hx
    obtain ⟨w, hw, hxw⟩ := hF1 _ hx
    intro g
    apply Subtype.ext
    change (GermSMul (GaloisGroupComparisonMap i0) R0 hR hinv g x : UP U Om) = x
    rw [germSMul_spec _ R0 hR hinv g x w hxw, hxw, ultraproduct_mk_eq_mk_iff]
    filter_upwards [hw] with i hi
    have hM : w i ∈ M i := (bot_le : (⊥ : IntermediateField (Nb i) (Om i)) ≤ M i) hi
    rw [germSequenceAction_of _ _ g w i hM]
    obtain ⟨n, hn⟩ := IntermediateField.mem_bot.mp hi
    have e : (⟨w i, hM⟩ : M i) = algebraMap (Nb i) (M i) n := Subtype.ext hn.symm
    rw [e, AlgEquiv.commutes]
    exact hn

end UltralimitFunctionField
end G
end PadicSections
