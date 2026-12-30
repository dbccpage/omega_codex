import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance

theorem main : AdelicAnalysis.St_bas → ScaledCharacterConductor → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → TwistedUnipotentMeanFiniteSum := by
  intro hbas hchrc hcmp _ _ _ _ _ _ _ _ _ hljC _ k _ _ v n c t J ν hc ht hJU hJc hν
  have Bs : AdeleComponentProperties k := hbas k
  have C : AdelicGLComponentProperties k n := hcmp k n
  obtain ⟨ρ, hρ⟩ := hchrc k v c hc
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨p1, p0⟩ := norm_unif Bs hϖ
  have t0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hρ.pos t0) p1
  obtain ⟨t₁, ht₁, le1, le2⟩ : ∃ t₁ : v.adicCompletion k, t₁ ≠ 0 ∧ ‖t₁‖ ≤ ‖t‖ ∧ ‖t₁‖ ≤ ρ := by
    refine ⟨ϖ.val ^ m * t, mul_ne_zero (pow_ne_zero _ ϖ.ne_zero) ht, ?_, ?_⟩
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left t0.le (pow_le_one₀ p0.le p1.le)
    · rw [norm_mul, norm_pow]; exact ((lt_div_iff₀ t0).1 hm).le
  obtain ⟨ε, h1, h2, h3⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg.exists_mean_of_relIndex_ne_zero J (KlS Bs C v t₁) (rel Bs C ht₁ J hJc)
  have hs : ∑ x ∈ ε.support, ε x = 1 := by
    have := h2 (fun _ => 1) 1 fun _ _ => rfl
    unfold act Finsupp.sum at this
    simpa using this
  have hsub : (Finsupp.onFinset ε.support (fun x => ε x * conj (psN v c x)) fun x hx => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hx)).support ⊆ ε.support := Finsupp.support_onFinset_subset
  refine ⟨Finsupp.onFinset ε.support (fun x => ε x * conj (psN v c x)) fun x hx => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hx),
    ⟨fun y hy => hJU y (h1 y (hsub hy)), ?_⟩, fun y hy => h1 y (hsub hy), fun θ hθ => funext fun g => ?_⟩
  · rw [Finsupp.onFinset_sum _ fun _ => zero_mul _, ← hs]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ε x * conj (psN v c x) * psN v c x = ε x
    rw [mul_assoc, Complex.conj_mul']
    unfold psN
    rw [norm_psi]; simp
  · have hf : Continuous fun y => θ (g * y) * conj (psN v c y) :=
      ((hljC k v n t θ ht hθ).continuous.comp (continuous_const.mul continuous_id)).mul (Complex.continuous_conj.comp ((chr_cont hρ).comp sup_cont))
    unfold eN
    rw [mean hν hJc h1 hs hf fun κ hκ => h3 _ (fun z hz hz' g' => ?_) κ hκ 1]
    · unfold act
      rw [Finsupp.onFinset_sum _ fun _ => zero_mul _]
      exact Finset.sum_congr rfl fun x _ => by ring
    · by_cases hg : g' ∈ J
      · rw [Set.indicator_of_mem (show g' * z ∈ (J : Set _) from J.mul_mem hg hz'), Set.indicator_of_mem (show g' ∈ (J : Set _) from hg)]
        have hz1 : z ∈ PrincipalCongruenceSubgroup₉ v n t₁ := hz
        have a1 : θ (g * (g' * z)) = θ (g * g') := by
          rw [← mul_assoc]
          exact hθ z ⟨hz1.1, fun a b => (hz1.2 a b).trans le1⟩ (g * g')
        have a2 : psN v c (g' * z) = psN v c g' := by
          unfold psN
          rw [GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices.sup_mul (p := 0) (fun a b _ h => hJU g' hg a b h) (fun a b _ h => hJU z hz' a b h)]
          have := hρ.add (sup 0 g') (sup 0 z)
          rw [hρ.one _ ((sup_small Bs hz1).trans le2), mul_one] at this
          exact this
        show θ (g * (g' * z)) * conj (psN v c (g' * z)) = θ (g * g') * conj (psN v c g')
        rw [a1, a2]
      · have hg' : g' * z ∉ J := fun h => hg (by have := J.mul_mem h (J.inv_mem hz'); rwa [mul_inv_cancel_right] at this)
        rw [Set.indicator_of_notMem (show g' * z ∉ (J : Set _) from hg'), Set.indicator_of_notMem (show g' ∉ (J : Set _) from hg)]

end GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum
