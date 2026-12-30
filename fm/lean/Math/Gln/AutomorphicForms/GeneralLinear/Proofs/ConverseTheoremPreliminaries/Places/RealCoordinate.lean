import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealPlaceCoordinate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem placeCoord_infPart_eq_one (w' : InfinitePlace k) (a : Ad k) (h : a.1 w' = 1) : cz w' (pinf a) = 1 := by
  unfold cz pinf
  split_ifs with hw
  · have : (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a.1 w') : ℝ) = 1 := by rw [h, map_one]
    exact_mod_cast this
  · change InfinitePlace.Completion.extensionEmbedding w' (a.1 w') = 1
    rw [h, map_one]

theorem cz_pinf_eq_of_isReal (w : InfinitePlace k) (hw : w.IsReal) (e : w.Completion ≃+* ℝ) (a : Ad k) (x : ℝ)
    (h : a.1 w = e.symm x) : cz w (pinf a) = x := by
  unfold cz pinf
  rw [dif_pos hw]
  have := Real.ringHom_apply
    ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).toRingHom.comp e.symm.toRingHom) x
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  have h2 : (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a.1 w) : ℝ) = x := by rw [h]; exact this
  exact_mod_cast h2

theorem no_equiv (w : InfinitePlace k) (hw : w.IsReal) (e : w.Completion ≃+* ℂ) : False := by
  let f : ℂ ≃+* ℝ := e.symm.trans (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
  have h : f I * f I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f I)]

end GeneralLinearForms.Proofs₂.RealPlaceCoordinate
