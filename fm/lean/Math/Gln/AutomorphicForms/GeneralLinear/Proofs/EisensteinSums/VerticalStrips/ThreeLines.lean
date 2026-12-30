import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open Complex Filter Asymptotics
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ThreeLinesStripBound
open GeneralLinearForms.EisensteinSums GeneralLinearForms.SatakeSystemBackground

theorem main : St_3l := by
  intro F R C hR hd hB hC z hz
  obtain ⟨B, hB⟩ := hB
  have hset : {z : ℂ | |z.re| < R} = re ⁻¹' Set.Ioo (-R) R := by
    ext w; simp [abs_lt]
  rw [hset] at hd
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  refine PhragmenLindelof.vertical_strip hd ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩ (fun w hw => hC w (by rw [hw, abs_neg, abs_of_pos hR]))
    (fun w hw => hC w (by rw [hw, abs_of_pos hR])) h1 h2
  refine IsBigO.of_bound B ?_
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun w hw => ?_
  have : |w.re| < R := abs_lt.2 hw
  simpa using hB w this

end GeneralLinearForms.Proofs₂.ThreeLinesStripBound
