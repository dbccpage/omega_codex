import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriConjugateDualSymmetry
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → JacquetShalikaBound.SatakeParameterBoundAllNumberFields → ConjugateIsCuspForm → ConjugateSatakeParameters → DualIsCuspForm → DualSatakeParameters → PrincipalSeriesClassInvariance → St_Xdl → LabelledPrincipalSeries.PrincipalSeriesListConj → LabelledPrincipalSeries.PrincipalSeriesListUnique → LabelledPrincipalSeries.PrincipalSeriesListUnitarySymmetry := by
  intro hq hsatU hG2 hbarF hbarS hdlF hdlS hfuS hXdl hReductionModP hXuni k _ _ _ v ϖ t f L hL hF
  have hEig : ∀ᶠ u in cofinite, ∃ a, Sat u f.φ a := by
    obtain ⟨-, -, φ, F, ⟨hc, hS, -⟩, -⟩ := hF
    exact hS.mono fun w ⟨a, ha, _⟩ => ⟨a, ha⟩
  set d : Form k := ⟨f.n, f.pos, dl f.φ, hdlF k f.n f.φ f.cusp⟩ with hd
  set e : Form k := ⟨f.n, f.pos, fun g => conj (dl f.φ g), hbarF k f.n _ d.cusp⟩ with he
  have h1 := hXdl k v ϖ t f d L hL hF (hEig.mono fun u ⟨a, ha⟩ => ⟨a, ha, hdlS k u f.n f.φ a f.cusp.ne ha⟩)
  have h2 := hReductionModP k v ϖ t d e _ hL h1
    (hEig.mono fun u ⟨a, ha⟩ => ⟨a.map fun z => z⁻¹, hdlS k u f.n f.φ a f.cusp.ne ha, (hbarS k u f.n (dl f.φ)).1 _ (hdlS k u f.n f.φ a f.cusp.ne ha)⟩)
  have hfe : Same f e := hEig.mono fun u ⟨a, ha⟩ => ⟨a, ha, by
    have h3 := (hbarS k u f.n (dl f.φ)).1 _ (hdlS k u f.n f.φ a f.cusp.ne ha)
    have h4 := (hG2 k f u a ha).1
    rw [Multiset.map_map] at h3
    have h5 : (a.map ((fun z => conj z) ∘ fun z : ℂ => z⁻¹)) = a := by
      conv_rhs => rw [← h4]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp [map_inv₀]
    rw [h5] at h3
    exact h3⟩
  have h6 := hfuS k v ϖ t f e _ hfe h2
  have h7 := hXuni k v ϖ t f f L _ hL hF h6 (hEig.mono fun u ⟨a, ha⟩ => ⟨a, ha, ha⟩)
  conv_rhs => rw [h7]
  rw [List.map_map, ← Multiset.map_coe, Multiset.coe_reverse]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [map_inv₀]

end GeneralLinearForms.Proofs₂.IwahoriConjugateDualSymmetry
