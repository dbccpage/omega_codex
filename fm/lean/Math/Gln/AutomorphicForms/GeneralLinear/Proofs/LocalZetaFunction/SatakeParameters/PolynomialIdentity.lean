import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.EventualNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakePolynomialIdentity₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalIntegralShift

theorem main : ProductAtInverseTwistedParameters := by
  intro qq m b e N P c₀ i ε hq hb hb0 he hdat
  have hL : 0 < Real.log qq := Real.log_pos hq
  have shape : ∀ s : ℂ, (∏ r, (((b.map fun z => (e * exp (-(s - 1 / 2) * Real.log qq) * z)⁻¹).powersetCard (i r)).map fun I => (P r).eval (c₀ r * I.prod ^ ε r)).prod) =
      ((Finset.univ : Finset (Fin N)).val.map fun r => ((b.powersetCard (i r)).map fun J => (P r).eval ((c₀ r * ((e ^ J.card * J.prod)⁻¹) ^ ε r) * exp ((((J.card : ℤ) * ε r : ℤ) : ℂ) * ((s - 1 / 2) * Real.log qq)))).prod).prod := by
    intro s
    show ((Finset.univ : Finset (Fin N)).val.map _).prod = _
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    rw [Multiset.powersetCard_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun J hJ => ?_
    have hJ0 : J.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hb0 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hJ).1 h0)
    simp only [Function.comp]
    rw [prodInv, argument_eq_const_mul_exp e J.prod (c₀ r) (Real.log qq) J.card (ε r) he hJ0 s]
  constructor
  · have : (fun s : ℂ => ∏ r, (((b.map fun z => (e * exp (-(s - 1 / 2) * Real.log qq) * z)⁻¹).powersetCard (i r)).map fun I => (P r).eval (c₀ r * I.prod ^ ε r)).prod) = fun s => _ := funext shape
    rw [this]
    refine differentiable_multiset_map_prod _ _ fun r _ => differentiable_multiset_map_prod _ _ fun J _ => ?_
    exact (P r).differentiable.comp ((differentiable_const _).mul (Complex.differentiable_exp.comp ((differentiable_const _).mul (((differentiable_id.sub_const _)).mul_const _))))
  · intro h0
    have hev : ∀ᶠ s : ℝ in atTop, ∀ r ∈ (Finset.univ : Finset (Fin N)), ∀ J ∈ (b.powersetCard (i r)).toFinset,
        (P r).eval ((c₀ r * ((e ^ J.card * J.prod)⁻¹) ^ ε r) * exp ((((J.card : ℤ) * ε r : ℤ) : ℂ) * (((s : ℂ) - 1 / 2) * Real.log qq))) ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro r _
      rw [Filter.eventually_all_finset]
      intro J hJ
      have hJ' := Multiset.mem_powersetCard.1 (Multiset.mem_toFinset.1 hJ)
      have hJ0 : J.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hb0 (Multiset.mem_of_le hJ'.1 h0)
      obtain ⟨hP, hc, hi, -, hε⟩ := hdat r
      have hD : c₀ r * ((e ^ J.card * J.prod)⁻¹) ^ ε r ≠ 0 := mul_ne_zero hc (zpow_ne_zero _ (inv_ne_zero (mul_ne_zero (pow_ne_zero _ he) hJ0)))
      have hl : (((J.card : ℤ) * ε r : ℤ) : ℝ) * Real.log qq ≠ 0 := by
        refine mul_ne_zero ?_ hL.ne'
        have : (J.card : ℤ) * ε r ≠ 0 := mul_ne_zero (by rw [hJ'.2]; exact_mod_cast hi.ne') hε
        exact_mod_cast this
      filter_upwards [evNe (P r) hP _ hD _ hl] with s hs
      convert hs using 3
      push_cast; ring
    obtain ⟨s, hs⟩ := hev.exists
    have := congrFun h0 (s : ℂ)
    simp only [Pi.zero_apply] at this
    rw [shape] at this
    refine Multiset.prod_ne_zero ?_ this
    intro hz
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 hz
    refine Multiset.prod_ne_zero ?_ hr0
    intro hz'
    obtain ⟨J, hJ, hJ0⟩ := Multiset.mem_map.1 hz'
    exact hs r (Finset.mem_univ r) J (Multiset.mem_toFinset.2 hJ) hJ0

end GeneralLinearForms.Proofs₂.SatakePolynomialIdentity₂
