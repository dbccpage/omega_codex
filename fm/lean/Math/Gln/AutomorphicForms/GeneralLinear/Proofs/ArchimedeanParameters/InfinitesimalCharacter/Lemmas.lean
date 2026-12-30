import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RankOne

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem g0 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]

theorem main : St_c2 := by
  intro 𝕜 _ x hd H
  have h := H (-x.2)
  simp only [ArchimedeanConverse.pL, ArchimedeanConverse.reducedGammaFactorProd, Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe, List.prod_cons, List.prod_nil, mul_one,
    iL, iR, wt, if_pos hd, Prod.fst_add, Prod.snd_add, add_zero, neg_add_cancel, sub_zero, zero_add] at h
  rcases Int.emod_two_eq_zero_or_one x.1 with e | e
  · have e1 : (x.1 + 1) % 2 = 1 := by omega
    have e2 : (-x.1) % 2 = 0 := by omega
    have e3 : (-1 + -x.1) % 2 = 1 := by omega
    simp [e, e1, e2, e3, g0, Gammaℝ_one] at h
  · have e1 : (x.1 + 1) % 2 = 0 := by omega
    have e2 : (-x.1) % 2 = 1 := by omega
    have e3 : (-1 + -x.1) % 2 = 0 := by omega
    simp [e, e1, e2, e3, g0, Gammaℝ_one] at h

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLemmas
