import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.ResidueStatements

universe u

namespace PadicSections
namespace K

open B

private theorem laurentResidueMulDeriv_X_eq_coeff {k : Type u} [Field k] (a : LaurentSeries k) :
    PadicSections.V.LaurentResidueMulDeriv a PadicSections.V.LaurentSeriesX = a.coeff (-1) := by
  unfold PadicSections.V.LaurentResidueMulDeriv PadicSections.V.LaurentSeriesX
  rw [finsum_eq_single _ (1 : ℤ)]
  · simp
  · intro n hn
    simp [hn]

theorem residue_zero_of_regular : ResidueZeroOfRegular.{u} := by
  intro k F _ _ _ _ _ V r hr η K hK f hf
  obtain ⟨t, φ, ⟨ht, hφt, hreg⟩, hrφ⟩ := hr
  obtain ⟨h, hη, hh⟩ := ((hK (-K)).2 le_rfl) V t ht
  have hE : -((-K) V) = K V := by simp
  rw [hE] at hh
  have hft := hf t ht
  have hv : V.1.valuation (f * h) ≤ 1 := by
    rw [map_mul]
    calc V.1.valuation f * V.1.valuation h
        ≤ V.1.valuation t ^ (-(K V)) * V.1.valuation t ^ (K V) := mul_le_mul' hft hh
      _ = 1 := by
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Voc_unif_ne_zero V ht))]
  rw [hη, smul_smul, hrφ, hφt, laurentResidueMulDeriv_X_eq_coeff]
  exact (hreg (f * h)).1 hv (-1) (by norm_num)

end K
end PadicSections
