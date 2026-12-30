import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingConjugatePairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : TwistsAndConjugates.ConjugateFormExists → RankinSelbergIntegrals.St_ok0 → EulerProductPoles.AllFieldsEulerProductRules → WhittakerExponentBound.RankinSelbergPairContinuation := by
  intro hcj hok hapi k _ _ f g S a b hPa hPb
  obtain ⟨g', hg'⟩ := hcj k g
  have hC1 : satakeSystemTheory.Cusp S a := ⟨f, hPa⟩
  have hC2 : satakeSystemTheory.Cusp S (SatakeSystemBackground.cj b) := ⟨g', fun w hw => hg' w _ (hPb w hw)⟩
  obtain ⟨H, u, m, hd, _, hE, hm⟩ := hok.g3 k S a (SatakeSystemBackground.cj b) hC1 hC2
  have hcc : ∀ w, SatakeSystemBackground.cj (SatakeSystemBackground.cj b) w = b w := fun w => by
    unfold SatakeSystemBackground.cj; rw [Multiset.map_map]; simp
  simp only [hcc] at hE
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨H, u, hd, by simpa using hE⟩
  · refine ⟨fun s => H s * (s - 1 - u * I), u, hd.mul ((differentiable_id.sub_const _).sub_const _).differentiableOn, ?_⟩
    refine (hapi k).congr S _ _ _ _ (fun _ _ => rfl) (fun s hs => ?_) hE
    have h7 : s - 1 - u * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [pow_zero, div_one, mul_div_assoc, div_self h7, mul_one]

end GeneralLinearForms.Proofs₂.DoublingConjugatePairs
