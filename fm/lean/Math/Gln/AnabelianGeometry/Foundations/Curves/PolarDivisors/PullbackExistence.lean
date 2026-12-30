import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B

open Classical in
theorem exists_divisor_pullback : PuE := by
  intro k F E _ _ _ _ _ hF hE a D
  classical
  choose t ht using fun V : HPlace k F => PadicSections.G.SUnitFiniteGeneration.unif_ex hF V
  have hat : ∀ V, a (t V) ≠ 0 := fun V h0 =>
    Voc_unif_ne_zero V (ht V) (by
      have : t V = 0 := a.toRingHom.injective (by simpa using h0)
      rw [this, map_zero])
  choose Dt hDt using fun V : HPlace k F => PadicSections.G.CapCntZ.div_exists hE (hat V)
  refine ⟨∑ V ∈ D.support, D V • (Dt V).filter (fun W => W.1.comap a.toRingHom = V.1), ?_⟩
  intro W V s u hWV hs hu
  have hval : (∑ V ∈ D.support, D V • (Dt V).filter (fun W => W.1.comap a.toRingHom = V.1)) W =
      D V * Dt V W := by
    rw [Finsupp.finsetSum_apply]
    by_cases hV : V ∈ D.support
    · rw [Finset.sum_eq_single V]
      · rw [Finsupp.smul_apply, Finsupp.filter_apply, if_pos hWV, smul_eq_mul]
      · intro V' _ hne
        rw [Finsupp.smul_apply, Finsupp.filter_apply, if_neg, smul_zero]
        intro h
        exact hne (Subtype.ext (h.symm.trans hWV))
      · intro h; exact absurd hV h
    · have h0 : D V = 0 := by simpa using hV
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun V' hV' => ?_
      rw [Finsupp.smul_apply, Finsupp.filter_apply]
      split_ifs with h
      · have : V' = V := Subtype.ext (h.symm.trans hWV)
        subst this; exact absurd hV' hV
      · rw [smul_zero]
  rw [hval, zpow_mul']
  have hb : PadicSections.G.VBelow a W V := hWV.symm
  rw [PadicSections.G.PullbackExistsPrincipal.valuation_map_uniformizer_eq₃ a hb hs (ht V), hDt V W u hu]

end PadicSections.G.ZarhinThetaJacobians
