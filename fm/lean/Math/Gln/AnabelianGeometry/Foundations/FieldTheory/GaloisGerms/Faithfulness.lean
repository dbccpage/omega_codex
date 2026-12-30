import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.GroupAction

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]
  {M : ∀ i, IntermediateField (Nb i) (Om i)} {dg : ∀ i, Om i → ℕ}

def GaloisGroupComparisonMap (i0 : ℕ) (i : ℕ) (g : M i0 ≃ₐ[Nb i0] M i0) : M i ≃ₐ[Nb i] M i :=
  open Classical in
  if h : Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0)) then h.some.symm g else 1

theorem galoisGroupComparisonMap_of (i0 i : ℕ) (h : Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0))) :
    GaloisGroupComparisonMap (M := M) i0 i = h.some.symm := by
  funext g; unfold GaloisGroupComparisonMap; rw [dif_pos h]

theorem exists_eventually_galoisGroup_mulEquiv {d : ℕ}
    (hG : ∀ᶠ i in (U : Filter ℕ), FiniteDimensional (Nb i) (M i) ∧ IsGalois (Nb i) (M i) ∧
      Module.finrank (Nb i) (M i) = d) :
    0 < d ∧ ∃ i0, Nat.card (M i0 ≃ₐ[Nb i0] M i0) = d ∧
      ∀ᶠ i in (U : Filter ℕ), Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0)) := by
  have hc : ∀ᶠ i in (U : Filter ℕ), Nat.card (M i ≃ₐ[Nb i] M i) = d := by
    filter_upwards [hG] with i ⟨h1, h2, h3⟩
    rw [IsGalois.card_aut_eq_finrank, h3]
  have hd : 0 < d := by
    obtain ⟨i, h1, _, h3⟩ := hG.exists
    rw [← h3]; exact Module.finrank_pos
  exact ⟨hd, exists_eventually_mulEquiv_of_card_eq₂ hd hc⟩

theorem eventually_galoisGroupComparisonMap_mul (i0 : ℕ)
    (hiso : ∀ᶠ i in (U : Filter ℕ), Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0))) :
    ∀ᶠ i in (U : Filter ℕ), ∀ g h, GaloisGroupComparisonMap (M := M) i0 i (g * h) =
      GaloisGroupComparisonMap i0 i g * GaloisGroupComparisonMap i0 i h := by
  filter_upwards [hiso] with i hn
  intro g h
  rw [galoisGroupComparisonMap_of i0 i hn]
  exact map_mul hn.some.symm g h

theorem germ_action_faithful (i0 : ℕ) (R0 : Subfield (UP U Om))
    (hR : (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg)
    (hinv : ∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i),
      dg i ((σ y : M i) : Om i) = dg i (y : Om i))
    (hφ : ∀ᶠ i in (U : Filter ℕ), ∀ g h, GaloisGroupComparisonMap (M := M) i0 i (g * h) =
      GaloisGroupComparisonMap i0 i g * GaloisGroupComparisonMap i0 i h)
    {R C : ℕ} (ys : ∀ i, Fin R → M i) (hyC : ∀ᶠ i in (U : Filter ℕ), ∀ t, dg i (ys i t : Om i) ≤ C)
    (hys : ∀ᶠ i in (U : Filter ℕ), ∀ σ : M i ≃ₐ[Nb i] M i, (∀ t, σ (ys i t) = ys i t) → σ = 1)
    (hiso : ∀ᶠ i in (U : Filter ℕ), Nonempty ((M i ≃ₐ[Nb i] M i) ≃* (M i0 ≃ₐ[Nb i0] M i0))) :
    letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
    FaithfulSMul (M i0 ≃ₐ[Nb i0] M i0) R0 := by
  letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
  refine ⟨fun {g1 g2} h => ?_⟩
  have hx : ∀ t, mk U (fun i => (ys i t : Om i)) ∈ R0 := fun t => by
    show _ ∈ (R0 : Set (UP U Om))
    rw [hR]
    exact ⟨_, Filter.Eventually.of_forall fun i => (ys i t).2,
      ⟨C, by filter_upwards [hyC] with i hi; exact hi t⟩, rfl⟩
  have ht : ∀ t, ∀ᶠ i in (U : Filter ℕ),
      GermSequenceAction M (GaloisGroupComparisonMap i0) g1 (fun i => (ys i t : Om i)) i =
        GermSequenceAction M (GaloisGroupComparisonMap i0) g2 (fun i => (ys i t : Om i)) i := by
    intro t
    have := congrArg Subtype.val (h ⟨_, hx t⟩)
    change (GermSMul (GaloisGroupComparisonMap i0) R0 hR hinv g1 ⟨_, hx t⟩ : UP U Om) =
      GermSMul (GaloisGroupComparisonMap i0) R0 hR hinv g2 ⟨_, hx t⟩ at this
    rw [germSMul_spec _ R0 hR hinv g1 _ _ rfl, germSMul_spec _ R0 hR hinv g2 _ _ rfl,
      ultraproduct_mk_eq_mk_iff] at this
    exact this
  obtain ⟨i, hi, hs, hn⟩ := ((Filter.eventually_all.mpr ht).and (hys.and hiso)).exists
  have hi' : ∀ t, GaloisGroupComparisonMap i0 i g1 (ys i t) = GaloisGroupComparisonMap i0 i g2 (ys i t) := fun t => by
    have := hi t
    rw [germSequenceAction_of _ _ g1 _ i (ys i t).2, germSequenceAction_of _ _ g2 _ i (ys i t).2] at this
    exact Subtype.ext this
  have hσ := hs ((GaloisGroupComparisonMap i0 i g2)⁻¹ * GaloisGroupComparisonMap i0 i g1) (fun t => by
    rw [AlgEquiv.mul_apply, hi' t, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
  have h12 : GaloisGroupComparisonMap i0 i g2 = GaloisGroupComparisonMap i0 i g1 := inv_mul_eq_one.mp hσ
  rw [galoisGroupComparisonMap_of i0 i hn] at h12
  exact (hn.some.symm.injective h12).symm

end UltralimitFunctionField
end G
end PadicSections
