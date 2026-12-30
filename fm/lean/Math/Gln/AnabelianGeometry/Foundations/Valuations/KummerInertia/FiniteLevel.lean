import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.RootMinimalPolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.Transitivity

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_algEquiv_stabilizing_mul_root {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) {ζ : L}
    (hz1 : ζ ^ (l ^ c) = 1) (hzv : O.valuation (algebraMap L A ζ) = 1) :
    ∃ σ : A ≃ₐ[L] A, (∀ x, σ x ∈ O ↔ x ∈ O) ∧ σ y = algebraMap L A ζ * y := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  have : Normal L A := inferInstance
  have hy' : (algebraMap L A ζ * y) ^ (l ^ c) = algebraMap L A t0 := by
    rw [mul_pow, ← map_pow, hz1, map_one, one_mul, hy]
  have hm : minpoly L (algebraMap L A ζ * y) = minpoly L y := by
    rw [minpoly_root_localParameter h hl hy, minpoly_root_localParameter h hl hy']
  obtain ⟨σ0, hσ0⟩ := (Normal.minpoly_eq_iff_mem_orbit A).1 hm
  have hσ0' : σ0 y = algebraMap L A ζ * y := hσ0
  set F := IntermediateField.adjoin L {y}
  have hinv := valuation_aut_eq_on_adjoin_root h hl hy hzv σ0 hσ0'
  have : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.tower_top (K := L) F
  obtain ⟨τ, hτ⟩ := exists_algEquiv_valuationSubring_of_comap_eq (F := F) O (O.comap (σ0 : A →+* A)) (fun a => by
    change (a : A) ∈ O ↔ σ0 (a : A) ∈ O
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, hinv _ a.2])
  refine ⟨(τ.restrictScalars L).trans σ0, fun x => ?_, ?_⟩
  · exact hτ x
  · have hyF : y ∈ F := IntermediateField.mem_adjoin_simple_self L y
    have hτy : τ y = y := τ.commutes ⟨y, hyF⟩
    change σ0 (τ y) = _
    rw [hτy, hσ0']

end G
end PadicSections

end
