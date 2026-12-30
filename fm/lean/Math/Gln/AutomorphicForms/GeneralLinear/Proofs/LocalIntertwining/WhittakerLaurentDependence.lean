import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.IdentityExtension
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.WhittakerLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerLaurentDependence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem lp_congr {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (h : ∀ β ∈ Tor n, f β = g β) (hg : LPf g) : LPf f := by
  obtain ⟨p, N, hp⟩ := hg
  exact ⟨p, N, fun β hβ => by rw [h β hβ]; exact hp β hβ⟩

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties →
    LocalZetaFunction.TwistedUnipotentMeanFiniteSum → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → FamilyWhittakerIsLaurentPolynomial := by
  intro _ _ _ hlc hl hk _ _ _ _ _ _ hnu hnr _ hwl hnuF hE hL k _ _ v n c t f hc ht hf g
  obtain ⟨t', h0, hle, hcj⟩ := hk k v n t g⁻¹ ht
  have hI : ∀ β ∈ Tor n, IsInducedOfLevel v (List.ofFn β) t' fun x : GL (Fin n) (v.adicCompletion k) => f β (x * g) := by
    intro β hβ
    have hF := hf.1 β hβ
    refine ⟨fun y τ x hy => ?_, fun κ hκ x => ?_⟩
    · show f β (y * dg τ * x * g) = _ * f β (x * g)
      rw [mul_assoc]; exact hF.1 y τ (x * g) hy
    · show f β (x * κ * g) = f β (x * g)
      have := hF.2 _ (hcj κ hκ) (x * g)
      rw [← this]; congr 1
      simp [mul_assoc]
  obtain ⟨r₀, hr⟩ := hE k v n c t' hc h0
  obtain ⟨J, hJ, hJc⟩ := (hnr k v n).1 r₀
  haveI := (hlc k v).1
  obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n J hJc
  obtain ⟨e, _, _, he⟩ := hnuF k v n c t' J ν hc h0 (fun y hy => ((hJ y).1 hy).1) hJc hν
  refine lp_congr (g := fun β => (q v : ℂ) ^ (r₀ * dN n) * act e (fun x => f β (x * g)) (wl n)) (fun β hβ => ?_) ?_
  · obtain ⟨ℓ, h1, _⟩ := hr _ _ (hI β hβ).1 (hI β hβ).2
    have hs := (hwl k v n c _ t _ hc ht (hf.1 β hβ)).1 g
    have hc1 : Continuous fun x => f β (x * g) := (hl k v n t' _ h0 (hI β hβ).2).continuous
    have e1 : PrincipalSeriesWhittakerFunction v c (f β) g = ℓ := (hL k v n c _ _ _ ℓ 0 hc1 hc1 hs).1 ⟨r₀, h1⟩
    rw [e1, ← h1 r₀ le_rfl J ν hJ hν, he _ (hI β hβ).2]
  · exact GeneralLinearForms.Proofs₂.IdentityExtension.laurentPolynomial_smul₂ _ (GeneralLinearForms.Proofs₂.IdentityExtension.laurentPolynomial_act e (fun β x => f β (x * g)) (fun x => hf.2 (x * g)) (wl n))

end GeneralLinearForms.Proofs₂.WhittakerLaurentDependence
