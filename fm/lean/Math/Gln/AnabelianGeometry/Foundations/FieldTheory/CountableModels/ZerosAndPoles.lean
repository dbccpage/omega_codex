import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FiniteZerosPoles

open B

theorem zeros_fin (K L : Type) [Field K] [Field L] [Algebra K L] (hK : IsAlgClosed K)
    (hL : IsFunField K L) (f : L) (hf : f ≠ 0) :
    {V : HPlace K L | V.1.valuation f < 1}.Finite := by
  haveI := hK
  obtain ⟨-, hu, hd, -⟩ := V.CBaseT_base K L hL
  obtain ⟨D, hD⟩ := hd f hf
  refine D.support.finite_toSet.subset ?_
  intro V hV
  simp only [Set.mem_setOf_eq] at hV
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hu V
  rw [hD V t ht, h0, zpow_zero] at hV
  exact lt_irrefl _ hV

theorem poles_fin (K L : Type) [Field K] [Field L] [Algebra K L] (hK : IsAlgClosed K)
    (hL : IsFunField K L) (f : L) (hf : f ≠ 0) :
    {V : HPlace K L | ¬ V.1.valuation f ≤ 1}.Finite := by
  refine (zeros_fin K L hK hL f⁻¹ (inv_ne_zero hf)).subset ?_
  intro V hV
  simp only [Set.mem_setOf_eq, not_le] at hV ⊢
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hV

theorem mem_of_root {F : Type} [Field F] (V : ValuationSubring F) {a : F} (p : Polynomial F)
    (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ V) (ha : Polynomial.eval a p = 0) : a ∈ V := by
  have hlift : p ∈ Polynomial.lifts (algebraMap V F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hp
  have hi : IsIntegral V a := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, ha]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]
  exact y.2

end FiniteZerosPoles
end G
end PadicSections
