import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.TorusEquivariance
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → ReflectionMatrixIdentities → St_N → IntertwinerMapsPrincipalSeries := by
  intro hbas _ hmat hlcF _ _ _ _ _ _ _ _ _ _ _ hwl _ _ _ hN k _ _ v n μ _ A C a b t F hM hlen h0 ht hF
  have : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have hsc := ((hlcF k v).2.2 μ inferInstance).2.1
  have hi : A.length + 1 < n := by
    simp only [List.length_append, List.length_cons] at hlen; omega
  have ha : a ≠ 0 := fun e => h0 (by subst e; simp)
  have hb : b ≠ 0 := fun e => h0 (by subst e; simp)
  have g1 : (A ++ a :: b :: C).getD A.length 1 = a := by rw [gd, if_pos rfl]
  have g2 : (A ++ a :: b :: C).getD (A.length + 1) 1 = b := by rw [gd, if_neg (by omega), if_pos rfl]
  have spec : ∀ F : GL (Fin n) (v.adicCompletion k) → ℂ, IsInducedOfLevel v (A ++ a :: b :: C) t F → ∀ g, ∃ j₀, IsNormalisedIntertwiningValue v μ A.length (a / b) F g j₀ (NormalisedIntertwiningOperator v μ A.length (a / b) F g) := by
    intro F hF g
    obtain ⟨j₀, h⟩ := hN k v n μ A.length t g hM hi ht
    have := h _ F hlen h0 hF
    rw [g1, g2] at this
    exact ⟨j₀, this⟩
  have hint : ∀ F : GL (Fin n) (v.adicCompletion k) → ℂ, IsInducedOfLevel v (A ++ a :: b :: C) t F → ∀ g (r : ℝ), IntegrableOn (fun w => F (sI A.length * uI A.length w * g)) {w : v.adicCompletion k | ‖w‖ ≤ r} μ := by
    intro F hF g r
    have hc : Continuous F := (hwl k v n 1 _ t F one_ne_zero ht hF).2.2.2.1
    exact intg μ _ (hc.comp ((continuous_const.mul (continuous_simpleRootElement A.length)).mul continuous_const)) r
  have partR : ∀ (F : GL (Fin n) (v.adicCompletion k) → ℂ) x, NormalisedIntertwiningOperator v μ A.length (a / b) (fun g => F (g * x)) = fun g => NormalisedIntertwiningOperator v μ A.length (a / b) F (g * x) := by
    intro F x; funext g
    simp only [NormalisedIntertwiningOperator, IsNormalisedIntertwiningValue, mul_assoc]
  refine ⟨⟨?_, ?_⟩, partR F, ?_⟩
  · intro y τ g hy
    obtain ⟨j₁, h₁⟩ := spec F hF g
    obtain ⟨e1, he1⟩ := norm_ex (hbas k) (τ ⟨A.length, by omega⟩).ne_zero
    obtain ⟨e2, he2⟩ := norm_ex (hbas k) (τ ⟨A.length + 1, hi⟩).ne_zero
    obtain ⟨j, hj⟩ := exists_intertwining_value_unipotent_mul (hbas k) (hmat _ n) μ hi (a / b) hF.1 y (dg τ * g) hy _ _ (intertwining_value_diagonal_mul μ hsc A C a b ha hb hi hF.1 τ g e1 e2 he1 he2 j₁ _ h₁)
    rw [mul_assoc]
    exact nf_eq μ _ _ F _ j _ hj
  · intro κ hκ g
    have h1 := congrFun (partR F κ) g
    have h2 : (fun g => F (g * κ)) = F := funext fun g => hF.2 κ hκ g
    rw [h2] at h1
    exact h1.symm
  · intro z F' hF'
    funext g
    obtain ⟨j, hj⟩ := spec F hF g
    obtain ⟨j', hj'⟩ := spec F' hF' g
    exact nf_eq μ _ _ _ g _ _ (intertwining_value_smul_add μ _ _ F F' g z j j' _ _ (hint F hF g) (hint F' hF' g) hj hj')

end GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance
