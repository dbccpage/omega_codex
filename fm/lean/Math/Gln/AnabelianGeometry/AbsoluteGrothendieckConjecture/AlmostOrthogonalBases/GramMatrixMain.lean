import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.GramMatrix.Entries

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries

theorem C4a : gramMatrixBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB _ m Q Q' C c R hc
  refine ⟨max (max R 0) (C ^ 3 / c),
    fun n _ w w' Bn Gr hw hw' hwo hwo' hBn hGr hGrw hdet hlow => ?_⟩
  have hW := hB.hnorm
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  have hC'0 : 0 ≤ max (max R 0) (C ^ 3 / c) := le_max_of_le_left (le_max_right _ _)
  let Gr' : Matrix (Fin m) (Fin m) (S.PolydiscTateAlgebra S.F') := fun i k => ⟨Gr i k, hGr i k⟩
  have hGr' : (S.PolydiscTateAlgebra S.F').subtype.mapMatrix Gr' = Gr := by
    ext i k
    rfl
  have hdet' : ((Gr'.det : S.PolydiscTateAlgebra S.F') : S.PS) = Gr.det := by
    rw [← hGr']
    exact RingHom.map_det (S.PolydiscTateAlgebra S.F').subtype Gr'
  have hδ : Gr.det ∈ S.PolydiscTateAlgebra S.F' := hdet' ▸ (Gr'.det).2
  obtain ⟨z, hz, hdz⟩ := exists_mul_eq_one_of_mono_zero_unit S hW n hδ hdet
  have h1 : Gr'.det * ⟨z, hz⟩ = 1 := Subtype.ext (by
    show (Gr'.det : S.PS) * z = 1
    rw [hdet', hdz])
  have hu : IsUnit Gr'.det := ⟨⟨Gr'.det, ⟨z, hz⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let Gi : Matrix (Fin m) (Fin m) S.PS := (S.PolydiscTateAlgebra S.F').subtype.mapMatrix Gr'⁻¹
  have hGiGr : Gi * Gr = 1 := by
    rw [← hGr', ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
  have hGrGi : Gr * Gi = 1 := by
    rw [← hGr', ← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have hGi : ∀ i k, Gi i k ∈ S.PolydiscTateAlgebra S.F' := fun i k => (Gr'⁻¹ i k).2
  have bGr : ∀ i k, S.gauss (Gr i k) ≤ max (max R 0) (C ^ 3 / c) * (p : ℝ) ^ n := fun i k =>
    (gram_entry_norm_le S hW n w w' Bn Gr hw hw' hwo hwo' hBn hGr hGrw i k).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpn.le)
  have bGi : ∀ i k, S.gauss (Gi i k) ≤ max (max R 0) (C ^ 3 / c) * ((p : ℝ) ^ n)⁻¹ := by
    intro i k
    have hC := almostOrthonormal_const_pos S hW n w hwo i
    have h1 := norm_coeff_le_gram_row_norm S hW n hc w w' Bn Gr hwo hwo' hGr hGrw hlow (Gi i)
      (fun j => hGi i j) k
    have h2 : (⨆ l, S.gauss (∑ j, Gi i j * Gr j l)) ≤ 1 := by
      refine Real.iSup_le (fun l => ?_) zero_le_one
      rw [← Matrix.mul_apply, hGiGr, Matrix.one_apply]
      split_ifs
      · exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_one_le S
      · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂ S]
        exact zero_le_one
    have h3 : 0 ≤ C ^ 3 / c * ((p : ℝ) ^ n)⁻¹ :=
      mul_nonneg (div_nonneg (pow_nonneg hC.le 3) hc.le) (inv_nonneg.2 hpn.le)
    calc S.gauss (Gi i k) ≤ C ^ 3 / c * ((p : ℝ) ^ n)⁻¹ * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 h3)
      _ = C ^ 3 / c * ((p : ℝ) ^ n)⁻¹ := mul_one _
      _ ≤ max (max R 0) (C ^ 3 / c) * ((p : ℝ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hpn.le)
  refine ⟨Gi, hGi, hGrGi, hGiGr, ?_, ?_, ?_, ?_⟩
  · exact Real.iSup_le (fun i => Real.iSup_le (fun k => bGr i k) (mul_nonneg hC'0 hpn.le))
      (mul_nonneg hC'0 hpn.le)
  · exact Real.iSup_le (fun i => Real.iSup_le (fun k => bGi i k)
      (mul_nonneg hC'0 (inv_nonneg.2 hpn.le))) (mul_nonneg hC'0 (inv_nonneg.2 hpn.le))
  · exact fun i k => (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_le_gauss S _ (OP_top S (hGr i k))).trans (bGr i k)
  · exact fun i k => (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_le_gauss S _ (OP_top S (hGi i k))).trans (bGi i k)

end AbsoluteGrothendieck.UniformSenBounds.Core
