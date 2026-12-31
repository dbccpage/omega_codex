import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Lifts
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Places

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

def IsPairLift (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) (si : A ≃ₐ[L] A)
    (h : towerGaloisGroup₂ k L A l S)
    (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) : Prop :=
  (∀ y, τ (io y) = io (h y)) ∧
    ∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))

theorem isPairLift_L {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) (a : L) :
    τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a) := by
  rw [← hio, hτ.1, AlgEquiv.commutes]

theorem isPairLift_A {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) (b : A) :
    τ.symm (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si.symm b)) := by
  rw [RingEquiv.symm_apply_eq, hτ.2, AlgEquiv.apply_symm_apply]

theorem isPairLift_keeps (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) : KeepsBaseField (K := F) τ := by
  refine ⟨map_mem_range_of_map_generators hF τ (fun a => ⟨_, hτ.2 a⟩)
    (fun a => ⟨_, isPairLift_L hio hτ a⟩), ?_⟩
  refine map_mem_range_of_map_generators hF τ.symm
    (fun a => ⟨algebraMap A F (si.symm a), isPairLift_A hτ a⟩)
    (fun a => ⟨algebraMap L F a, ?_⟩)
  rw [RingEquiv.symm_apply_eq, isPairLift_L hio hτ a]

theorem isPairLift_mul {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si si' : A ≃ₐ[L] A} {h h' : towerGaloisGroup₂ k L A l S}
    {τ τ' : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) (hτ' : IsPairLift io si' h' τ') :
    IsPairLift io (si * si') (h * h') (τ'.trans τ) := by
  refine ⟨fun y => ?_, fun b => ?_⟩
  · simp only [RingEquiv.trans_apply, hτ'.1, hτ.1]; rfl
  · simp only [RingEquiv.trans_apply, hτ'.2, hτ.2]; rfl

theorem isPairLift_differ (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ τ' : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) (hτ' : IsPairLift io si h τ') :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧ ∀ x, τ' x = j (τ x) := by
  have hfix : ∀ f : F, (τ.symm.trans τ') (algebraMap F _ f) = algebraMap F _ f := by
    intro f
    let Q : Subfield F := RingHom.eqLocusField ((τ.symm.trans τ').toRingHom.comp (algebraMap F _))
      (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    refine mem_subfield_of_adjoin_eq_top (L := L) (A := A) hF Q (fun a => ?_) (fun a => ?_) f
    · change τ' (τ.symm _) = _
      rw [isPairLift_A hτ, hτ'.2, AlgEquiv.apply_symm_apply]
    · change τ' (τ.symm _) = _
      have e : τ.symm (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a) := by
        rw [RingEquiv.symm_apply_eq, isPairLift_L hio hτ a]
      rw [e]
      exact isPairLift_L hio hτ' a
  refine ⟨AlgEquiv.ofRingEquiv (f := τ.symm.trans τ') hfix, fun y => ?_, fun x => ?_⟩
  · change τ' (τ.symm (io y)) = io y
    have e : τ.symm (io y) = io (h.symm y) := by
      rw [RingEquiv.symm_apply_eq, hτ.1, AlgEquiv.apply_symm_apply]
    rw [e, hτ'.1, AlgEquiv.apply_symm_apply]
  · change τ' x = τ' (τ.symm (τ x))
    rw [RingEquiv.symm_apply_apply]

theorem eq_one_of_twStab_eq_bot {W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)} (hW : twStab W = ⊥)
    {j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)} (hj : ∀ m, j m ∈ W.1 ↔ m ∈ W.1) : j = 1 := by
  have hm : j ∈ twStab W := hj
  rw [hW] at hm
  exact Subgroup.mem_bot.mp hm

end

end G
end PadicSections

end
