import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_valuationSubring_comap_eq_and_below_eq {p : ℕ} (x : B.HPlace ka K) (P : ValuationSubring (constantExtensionSubfield p K))
    (hP : constantExtensionPlaceOver x P) (hPt : P ≠ ⊤) :
    ∃ O : ValuationSubring (Cl K), O.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = P ∧ O ≠ ⊤ ∧
      below O = x.1 := by
  obtain ⟨O, hO⟩ := ptAvgVal_ext (F := constantExtensionSubfield p K) (E := Cl K) P
  refine ⟨O, hO, ?_, ?_⟩
  · rintro rfl; apply hPt; rw [← hO]; ext z; simp
  · ext a
    change algebraMap K (Cl K) a ∈ O ↔ a ∈ x.1
    rw [← hP a, ← hO]
    rfl

theorem comap_galois_ne_top_and_below_eq (x : B.HPlace ka K) (ph : GK K) (O : ValuationSubring (Cl K))
    (hOt : O ≠ ⊤) (hb : below O = x.1) :
    O.comap (ph : Cl K →+* Cl K) ≠ ⊤ ∧ below (O.comap (ph : Cl K →+* Cl K)) = x.1 := by
  refine ⟨?_, ?_⟩
  · intro h
    apply hOt
    ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have : ph.symm z ∈ O.comap (ph : Cl K →+* Cl K) := by rw [h]; trivial
    simpa using this
  · rw [← hb]
    ext a
    change ph (algebraMap K (Cl K) a) ∈ O ↔ algebraMap K (Cl K) a ∈ O
    rw [ph.commutes]

theorem valuation_frobenius_quotient {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    (ph : GK K) (y : Cl K) (hy0 : y ≠ 0) (u : constantExtensionSubfield p K)
    (hu : (u : Cl K) * y ^ Nat.card ka = ph y) (x : B.HPlace ka K)
    (hyx : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → below w = x.1 → w.valuation y = 1)
    (P : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hP : constantExtensionPlaceOver x P.1) :
    ∃ c : ClosureConstantField (K := K) p, letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); PadicSections.V.IsValueAtPlace P u c := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ hp hK
  obtain ⟨O, hO, hOt, hb⟩ := exists_valuationSubring_comap_eq_and_below_eq x P.1 hP P.2.2
  obtain ⟨hOt', hb'⟩ := comap_galois_ne_top_and_below_eq x ph O hOt hb
  have h1 := hyx O hOt hb
  have h2 := hyx _ hOt' hb'
  have hphy0 : ph y ≠ 0 := by simpa using hy0
  have h3 : O.valuation (ph y) = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hy0] at h2
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hphy0]
    refine ⟨h2.1, ?_⟩
    have := h2.2
    change ph y⁻¹ ∈ O at this
    rwa [map_inv₀] at this
  have hq0 : y ^ Nat.card ka ≠ 0 := pow_ne_zero _ hy0
  have hu' : (u : Cl K) = ph y / y ^ Nat.card ka := by rw [← hu, mul_div_cancel_right₀ _ hq0]
  have h4 : O.valuation (u : Cl K) = 1 := by
    rw [hu', map_div₀, h3, map_pow, h1, one_pow, div_one]
  have h5 : P.1.valuation u ≤ 1 := by
    rw [P.1.valuation_le_one_iff, ← hO]
    change (u : Cl K) ∈ O
    rw [← O.valuation_le_one_iff, h4]
  have hdeg : P.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF P
  obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₂ P hdeg u h5
  exact ⟨c, hc⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
