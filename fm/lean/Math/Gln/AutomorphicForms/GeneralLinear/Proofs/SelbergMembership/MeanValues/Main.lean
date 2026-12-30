import Gln.AutomorphicForms.GeneralLinear.SelbergClass.TracePolynomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.MeanValues.Density

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_pol
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → SatakeSystems.ProductsAndWeakLiftsTransfer → TraceMeans.St_mean → TraceMeans.St_word → SelbergMembership.St_pol := by
  intro hq ok inp hm hw k _ _ S hP r f a ha P p M hp hM
  have q2 := (hq k).1
  have api := ok.api k
  by_cases h0 : ∀ v ∉ S, p v = 0
  · exact Or.inl h0
  refine Or.inr fun ε hε => ?_
  push Not at h0
  obtain ⟨w, hw1, hw2⟩ := h0
  have hx := pol_mem hw api ((inp k).1 S hP) a (fun i => ⟨⟨f i, (ha i).1⟩, (ha i).2⟩) P
  simp only [← hp] at hx
  obtain ⟨N, hN, T⟩ := sq_mean q2 hm api hx fun h => hw2 (by simpa [hw1] using congrFun h w)
  rw [TraceMeansLimitLaw.mean_congr S (ψ := fun v => p v * conj (p v)) fun v hv => by simp only [if_neg hv]] at T
  exact dens q2 (hm k S).1 ((norm_pos_iff.2 hw2).trans_le (hM w hw1)) hM hN T hε

end GeneralLinearForms.Proofs₂.SelbergMembership_pol
