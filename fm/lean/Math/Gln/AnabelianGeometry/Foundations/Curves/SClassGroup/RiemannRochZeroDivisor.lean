import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₂₀ {V : HPlace ka K} {s t : K} (hs : IsUnif V s) (ht : IsUnif V t) :
    V.1.valuation s = V.1.valuation t :=
  le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

theorem finrank_riemannRochSpace_zero_le_one (hF : IsFunField ka K) :
    Module.finrank ka (LSp (0 : HDiv ka K)) ≤ 1 := by
  have hle : LSp (0 : HDiv ka K) ≤ Submodule.span ka {(1 : K)} := by
    apply Submodule.span_le.2
    intro f hf
    have hf' : InL (0 : HDiv ka K) f := hf
    by_cases halg : IsAlgebraic ka f
    · obtain ⟨c, rfl⟩ := hF.2.2 f halg
      rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exfalso
      have hti : Transcendental ka f⁻¹ := fun h => halg (IsAlgebraic.inv_iff.1 h)
      obtain ⟨Q, hQ⟩ := PadicSections.Y.exists_zero_of_transcendental₂ hti
      obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF Q
      have h1 := hf' Q t ht
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h1
      have hf0 : f ≠ 0 := by
        rintro rfl; exact halg isAlgebraic_zero
      have h2 : Q.1.valuation f * Q.1.valuation f⁻¹ ≤ 1 * Q.1.valuation f⁻¹ :=
        mul_le_mul_of_nonneg_right h1 zero_le
      rw [one_mul, ← map_mul, mul_inv_cancel₀ hf0, map_one] at h2
      exact absurd (lt_of_le_of_lt h2 hQ) (lt_irrefl _)
  calc Module.finrank ka (LSp (0 : HDiv ka K))
      ≤ Module.finrank ka (Submodule.span ka {(1 : K)}) := Submodule.finrank_mono hle
    _ ≤ 1 := by
      have := finrank_span_le_card (R := ka) ({(1 : K)} : Set K)
      simpa using this

end G
end PadicSections
