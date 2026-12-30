import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.BoundedHolomorphic
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VerticalStripInterpolation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → St_3l → St_strip → FourierCoefficientsOfFamily → AutomorphicOfThreeLinesData := by
  intro hq hcos _ _ _ _ _ h3 hstrip hsfs k _ _ _ n c S a b R Gl F W D hR h0 T
  obtain ⟨Θ, h1, -, hcont⟩ := hstrip (G k n) D R Gl F hR T.dense T.ent T.eqc
  have sg : ∀ g, IsBoundedHolomorphicOnStrip R (Θ g) := fun g => ⟨(h1 g).1, (h1 g).2.1⟩
  have ln : ∀ g (z : ℂ), |z.re| = R → Θ g z = Gl z g := fun g => (h1 g).2.2
  have z0 : |(0 : ℂ).re| ≤ R := by simpa using hR.le
  have hRR : |((R : ℝ) : ℂ).re| = R := by simpa using hR.le
  obtain ⟨C, r, hC⟩ := T.mg
  have bd : ∀ g (z : ℂ), |z.re| ≤ R → ‖Θ g z‖ ≤ C * hh g ^ r := fun g =>
    bd3 h3 hR (sg g) _ fun z hz => by rw [ln g z hz]; exact hC z hz g
  have tr : ∀ g g', (∀ z : ℂ, |z.re| = R → Gl z g = Gl z g') → Θ g 0 = Θ g' 0 := by
    intro g g' h
    have := eq0 h3 hR ((sg g).sub (sg g')) fun z hz => by rw [ln g z hz, ln g' z hz, h z hz, sub_self]
    exact sub_eq_zero.1 this
  refine ⟨fun g => Θ g 0, ⟨r, ?_, C, fun g => bd g 0 z0⟩, fun γ g hγ => tr _ _ fun z hz => T.inv z hz γ g hγ, fun t => ?_, ?_, fun u hu => ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact hcont.comp_continuous (f := fun g => (g, (0 : ℂ))) (by fun_prop) fun g => z0
  · obtain ⟨w, e, h⟩ := T.cen t
    refine ⟨w, fun g => ?_⟩
    have := eq0 h3 hR ((sg (blockScalarDiagonal n t * g)).sub (((IsBoundedHolomorphicOnStrip.const w).mul (stripBounded_exp e)).mul (sg g))) fun z hz => by
      rw [ln _ z hz, ln g z hz, h z hz, sub_self]
    simpa [sub_eq_zero] using this
  · obtain ⟨M, hM, h⟩ := T.lev
    exact ⟨M, hM, fun y g hy => tr _ _ fun z hz => h z hz y g hy⟩
  · have := (T.sat R hRR u hu).1
    simpa [aZ] using this
  · exact fun x hx g => tr _ _ fun z hz => (T.sat z hz u hu).2.1 x hx g
  · intro ϖ hϖ i hi g
    have hfin := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hcos k u n i ϖ hϖ hi
    have q1 : 1 ≤ q u := le_trans one_le_two ((hq k).1 u)
    have := eq0 h3 hR ((IsBoundedHolomorphicOnStrip.sum hfin.toFinset (fun h => Θ (g * finitePlaceEmbedding u h.out)) fun h _ => sg _).sub
      (((IsBoundedHolomorphicOnStrip.const (((√(q u) : ℝ) : ℂ) ^ (i * (n - i)))).mul (SG_esymm_add_map_mul_cpow (q u) q1 (a u) (b u) i)).mul (sg g))) fun z hz => by
        have e := (T.sat z hz u hu).2.2 ϖ hϖ i hi g
        unfold hecke at e
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at e
        rw [Finset.sum_congr rfl fun h _ => ln _ z hz, ln g z hz, e, sub_eq_zero]
        rfl
    unfold hecke
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, sub_eq_zero.1 this]
    simp
  · show (0 : ℂ) ∉ a u + b u
    rw [Multiset.mem_add]
    exact fun h => h.elim (h0 u hu).1 (h0 u hu).2
  · have sf : IsHolomorphicStripFamily R Θ := ⟨hcont, fun g => (sg g).1.differentiableOn, C, r, bd⟩
    have sf' := hsfs k n R Θ c 0 hR sf
    obtain ⟨C', r', hC'⟩ := sf'.mg
    obtain ⟨dW, ⟨BW, hBW⟩, W0, hW⟩ := T.one
    have hcl : closure {z : ℂ | |z.re| < R} ⊆ {z : ℂ | |z.re| ≤ R} :=
      closure_minimal (fun z (hz : |z.re| < R) => (le_of_lt hz : |z.re| ≤ R)) (isClosed_le (by fun_prop) continuous_const)
    have s1 : IsBoundedHolomorphicOnStrip R fun z => co c 0 (fun h => Θ h z) 1 := by
      refine ⟨⟨sf'.hol 1, ?_⟩, _, fun z hz => hC' 1 z hz⟩
      have : ContinuousOn (fun z : ℂ => co c 0 (fun h => Θ h z) (1 : G k n)) {z : ℂ | |z.re| ≤ R} :=
        sf'.cont.comp (f := fun z : ℂ => ((1 : G k n), z)) (by fun_prop) fun z hz => hz
      exact this.mono hcl
    have := eq0 h3 hR (s1.sub (IsBoundedHolomorphicOnStrip.of dW ⟨BW, hBW⟩)) fun z hz => by
      have e : (fun h => Θ h z) = Gl z := funext fun h => ln h z hz
      rw [e, hW z hz, sub_self]
    rw [sub_eq_zero.1 this]
    exact W0

end GeneralLinearForms.Proofs₂.VerticalStripInterpolation
