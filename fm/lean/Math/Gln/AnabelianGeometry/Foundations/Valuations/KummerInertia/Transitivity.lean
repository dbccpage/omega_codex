import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem valuationSubring_pow_mem_iff {A : Type} [Field A] (O : ValuationSubring A) {m : ℕ} (hm : m ≠ 0)
    (x : A) : x ^ m ∈ O ↔ x ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hm

theorem exists_algEquiv_valuationSubring_of_comap_eq {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]
    [Algebra.IsAlgebraic F A] (O1 O2 : ValuationSubring A)
    (h : ∀ a : F, algebraMap F A a ∈ O1 ↔ algebraMap F A a ∈ O2) :
    ∃ τ : A ≃ₐ[F] A, ∀ x, τ x ∈ O2 ↔ x ∈ O1 := by
  have : IsAlgClosure F A := ⟨inferInstance, inferInstance⟩
  have : Normal F A := inferInstance
  set S := separableClosure F A
  have : IsGalois F S := separableClosure.isGalois F A
  let W1 := O1.comap (algebraMap S A)
  let W2 := O2.comap (algebraMap S A)
  have htr : ∀ a : F, algebraMap F S a ∈ W1 ↔ algebraMap F S a ∈ W2 := by
    intro a
    change algebraMap S A (algebraMap F S a) ∈ O1 ↔ algebraMap S A (algebraMap F S a) ∈ O2
    rw [← IsScalarTower.algebraMap_apply]
    exact h a
  obtain ⟨g, hg⟩ := PadicSections.K.S3ValT.main F S inferInstance W1 W2 htr
  refine ⟨g.liftNormal A, fun x => ?_⟩
  have : IsPurelyInseparable S A := separableClosure.isPurelyInseparable F A
  obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S (ringExpChar S) x
  have hq : ringExpChar S ^ n ≠ 0 := pow_ne_zero _ (expChar_pos S (ringExpChar S)).ne'
  rw [← valuationSubring_pow_mem_iff O2 hq, ← valuationSubring_pow_mem_iff O1 hq, ← map_pow, ← hs,
    AlgEquiv.liftNormal_commutes]
  exact hg s

end G
end PadicSections

end
