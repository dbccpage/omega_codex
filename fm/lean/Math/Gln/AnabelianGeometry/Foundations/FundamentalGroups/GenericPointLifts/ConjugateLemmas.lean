import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.RestrictionToTower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem liftPreservesGeneratorConjugacy_mono {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S S' : Set (HPlace k L)} (h : S ⊆ S') :
    twT k L A l S ≤ twT k L A l S' := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le (⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, fun W hW hk hS =>
    E.2.2.2.2 W hW hk (fun ⟨V, hV, hc⟩ => hS ⟨V, h hV, hc⟩)⟩ :
      {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S' E}) le_rfl

theorem liftPreservesGeneratorConjugacy_lt {K : Type} [Field K] (V : ValuationSubring K) (x : K) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
    rw [← ValuationSubring.valuation_le_one_iff, not_le]
    have := V.valuation.one_lt_val_iff hx'
    rw [inv_inv] at this
    simp only [hx, false_or]
    exact this.symm

theorem liftPreservesGeneratorConjugacy_gen {A L F M : Type} [Field A] [Field L] [Field F] [Field M] [Algebra A F]
    [Algebra L F] [Algebra F M]
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤) (τ : M ≃+* M)
    (hA : ∀ b : A, ∃ f', τ (algebraMap F M (algebraMap A F b)) = algebraMap F M f')
    (hL : ∀ a : L, ∃ f', τ (algebraMap F M (algebraMap L F a)) = algebraMap F M f') :
    ∀ f : F, ∃ f', τ (algebraMap F M f) = algebraMap F M f' := by
  let K : Subfield F :=
    Subfield.comap (algebraMap F M) (Subfield.comap τ.toRingHom (algebraMap F M).fieldRange)
  have hK : ∀ f, f ∈ K ↔ ∃ f', τ (algebraMap F M f) = algebraMap F M f' := by
    intro f
    show τ (algebraMap F M f) ∈ (algebraMap F M).fieldRange ↔ _
    rw [RingHom.mem_fieldRange]
    exact exists_congr fun _ => eq_comm
  have hle : Subfield.closure (Set.range (algebraMap A F) ∪ Set.range (algebraMap L F)) ≤ K := by
    rw [Subfield.closure_le]
    rintro _ (⟨b, rfl⟩ | ⟨a, rfl⟩)
    · exact (hK _).2 (hA b)
    · exact (hK _).2 (hL a)
  intro f
  have hf : f ∈ (IntermediateField.adjoin A (Set.range (algebraMap L F))).toSubfield := by
    rw [hgen]; trivial
  rw [IntermediateField.adjoin_toSubfield] at hf
  exact (hK f).1 (hle hf)

theorem liftPreservesGeneratorConjugacy_J {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
    {S' : Set (HPlace A F)} (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l S')
    (D : SdDatum l) (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
    (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l S')
    (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y))
    (x' : D.E) (hx : ∀ y, Φ x' (io y) = io y) : x' ∈ sdJ D := by
  have h1 : eb (sdPi D x') = 1 := by
    refine AlgEquiv.ext fun y => ?_
    exact io.injective ((hRes x' y).symm.trans (hx y))
  have h2 : sdPi D x' = 1 := by
    have := congrArg eb.symm h1
    simpa using this
  exact (QuotientGroup.eq_one_iff x').1 h2

end G
end PadicSections

end
