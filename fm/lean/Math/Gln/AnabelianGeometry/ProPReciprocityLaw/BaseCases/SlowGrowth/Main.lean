import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Independent

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Seeds
open Comparison

theorem logarithmicGrowth_of {p : ℕ} [Fact p.Prime] (hM : ModelExists p) (hT : TaylorClasses p) :
    LogarithmicGrowth p := by
  intro K₀ n g Φ ι r z Z G
  obtain ⟨F, U, hF⟩ := hM _ _ _ Φ ι r z Z G
  obtain ⟨C, hC⟩ := integralsIndependent p _ _ _ Φ ι r z Z G F U hF
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨G.integral.not_dvd, G.integral.norm_y, G.integral.norm_d, N + 1, fun d i j => ?_⟩
  obtain ⟨h, hh, h1, h2⟩ := hT _ _ _ Φ ι r z Z G F U d i hF
  refine ((norm_le_pi_norm _ j).trans (hC _ h _ hh (fun a e => (h1 a e).trans (by simp)) h2)).trans ?_
  rw [pow_succ]
  gcongr
  · exact hN.le.trans (by gcongr; simp)
  · norm_num

end MainClauses.AnabelianReciprocity.ProP.Seeds
