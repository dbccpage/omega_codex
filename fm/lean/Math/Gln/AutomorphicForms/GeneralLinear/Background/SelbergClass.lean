import Gln.AutomorphicForms.GeneralLinear.Background.WeakLiftConsequences

open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

def ProductLFunctionInSelbergClass (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] : Prop := ∀ (r : ℕ) (f : Fin r → Form K), (∀ i, (f i).IsTemperedAtAlmostAllPlaces) →
  ∃ (T : Multiset ℝ) (c : ℕ → ℂ) (F : ℂ → ℂ) (β : Pl k → Multiset ℂ), 0 ∉ T ∧ Selberg ((Module.finrank ℚ K * ∏ i, (f i).n : ℕ) - (Module.finrank ℚ k * T.card : ℕ)) c F ∧
    (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → F s ≠ 0) ∧ IsEuler ∅ (fun v => eulerFactorPolynomial (β v)) F ∧ ∀ (v : Pl k) (a : Fin r → Pl K → Multiset ℂ),
      (∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ ∀ i, Sat w (f i).φ (a i w)) → β v + T.map (fun u : ℝ => qs v (u * I)) =
        ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, ((List.ofFn fun i => a i w).foldr ten {1}).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))
def SelbergClassOfLiftsAndProducts : Prop := LiftsAndProducts → HalfIntegralExponents → (∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], ProductLFunctionInSelbergClass k k ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], WPr K → WeakInduction k K → ProductLFunctionInSelbergClass k K) ∧ (AllWeakTransfers → ∀ (K : Type) [Field K] [NumberField K], ProductLFunctionInSelbergClass ℚ K)

end GeneralLinearForms.SatakeSystemBackground
