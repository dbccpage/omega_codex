import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas

open NumberField Filter RamanujanSelberg Matrix Complex Topology
open ModelCorollaries.Statement (InHalfPlane)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem s_order : St_order := fun f g s hs hf hg e => by
  refine meromorphicOrderAt_congr ((hf.frequently_eq_iff_eventuallyEq hg).1 ?_)
  have c : ContinuousWithinAt (fun x : ℝ => s + x) (Set.Ioi 0) 0 := by fun_prop
  have : Tendsto (fun x : ℝ => s + x) (𝓝[>] 0) (𝓝[≠] s) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using c.tendsto)
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) => by simpa using hx.ne')
  exact this.frequently ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).mono fun x (hx : 0 < x) => e _ (by simpa [hs] using hx)).frequently

end GeneralLinearForms.Link.LFunctionPoles₂
