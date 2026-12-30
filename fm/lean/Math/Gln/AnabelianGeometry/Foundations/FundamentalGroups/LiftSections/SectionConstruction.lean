import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.LiftKeepingPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

theorem mem_inducedLiftAutomorphisms_of_isPairLift
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    {D : SdDatum l} {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+*
      twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} {α : D.E ≃ₜ* D.E}
    (hτ : IsPairLift io si h τ) (hc : ∀ x, twIsConj τ (Φ x) (Φ (α x))) :
    α ∈ InducedLiftAutomorphisms io D Φ si h := ⟨τ, hτ.1, hτ.2, hc⟩

theorem exists_multiplicative_section_of_lifts (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (hAlg : Algebra.IsAlgebraic F AA)
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} (hW : twStab W = ⊥)
    (D : SdDatum l) (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (h : (A ≃ₐ[L] A) → towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
    (hh : ∀ si si', h (si * si') = h si * h si')
    (hex : ∀ si, ∃ τ, IsPairLift io si (h si) τ ∧ ∀ m, τ m ∈ W.1 ↔ m ∈ W.1) :
    ∃ a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E), (∀ si si' x, a (si * si') x = a si (a si' x)) ∧
      ∀ si, ∃ τ, IsPairLift io si (h si) τ ∧ (∀ m, τ m ∈ W.1 ↔ m ∈ W.1) ∧
        ∀ x, twIsConj τ (Φ x) (Φ (a si x)) := by
  haveI := hAlg
  choose s hs hsW using hex
  let a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E) := fun si =>
    Φ.trans ((GaloisConjContinuousAut (s si) (isPairLift_keeps hF hio (hs si))).trans Φ.symm)
  have ha : ∀ si x, Φ (a si x) =
      GaloisConjContinuousAut (s si) (isPairLift_keeps hF hio (hs si)) (Φ x) := by
    intro si x
    show Φ (Φ.symm _) = _
    exact ContinuousMulEquiv.apply_symm_apply _ _
  have hmul : ∀ si si' m, s (si * si') m = s si (s si' m) := by
    intro si si' m
    have h2 : IsPairLift io (si * si') (h si * h si') (s (si * si')) := by
      rw [← hh]; exact hs (si * si')
    exact isPairLift_uniqW hF hio hW (isPairLift_mul (hs si) (hs si')) h2
      (fun m => by
        change s si (s si' m) ∈ W.1 ↔ _
        rw [hsW, hsW]) (hsW (si * si')) m
  have hmulS : ∀ si si' m, (s (si * si')).symm m = (s si').symm ((s si).symm m) := by
    intro si si' m
    apply (s (si * si')).injective
    rw [RingEquiv.apply_symm_apply, hmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine ⟨a, fun si si' x => ?_, fun si => ⟨s si, hs si, hsW si, fun x m => ?_⟩⟩
  · apply Φ.injective
    rw [ha, ha, ha]
    ext m
    rw [galoisConjContinuousAut_apply, galoisConjContinuousAut_apply, galoisConjContinuousAut_apply, hmul, hmulS]
  · rw [ha]; rfl

end

end G
end PadicSections

end
