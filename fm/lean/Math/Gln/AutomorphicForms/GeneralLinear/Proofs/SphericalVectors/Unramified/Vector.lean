import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedVectorLemma
open GeneralLinearForms.SphericalVectors GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_avg → AdelicAnalysis.St_cusp → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → LocalZetaFunction.St_e0 → LocalZetaFunction.PrincipalSeriesLevelGeneration → LocalZetaFunction.ModelWhittakerFactorization → LocalZetaFunction.ClassClosedUnderSpan → St_vec := by
  intro hbas _ _ _ _ _ hcmp _ _ _ _ _ _ _ hcoL hwl _ _ _ hcusp _ _ hco4 _ hgenK hmdF hclsp k _ _ _ _ v f c L t₁ p F hc hL h0 ht0 ht hCl hM hIL hW
  have hχ : chX v (fun _ => 1) L = IwahoriForms.chU v L := by
    funext i t; unfold chX; rw [MonoidHom.one_apply, one_mul]
  have hChM : ChM v (IwahoriForms.chU v L) := hχ ▸ torusChar_multiplicative v (fun _ => 1) L h0
  have hCh1 : IsTrivialOnOneUnits v t₁ (IwahoriForms.chU v L) := hχ ▸ torusChar_trivial_on_congruence hbas v (fun _ => 1) L t₁ ht (fun _ _ _ => rfl)
  obtain ⟨μ, hμ⟩ := hgenK k v f.n t₁ (IwahoriForms.chU v L) F ht0 ht hChM hCh1 hIL.1 hIL.2
  obtain ⟨hInd, ⟨t, htt, hLj⟩, hrel⟩ := id hM
  obtain ⟨hcf, -, -⟩ := id hCl
  have hpc : Continuous p := hcf.cont
  have hCu : IsCuspidalFunction₂ p := (hcusp k f.n p).1 hcf
  have W0 := hwl k v f.n c L t (E0 v t₁ (IwahoriForms.chU v L)) hc htt ⟨hInd, hLj⟩
  obtain ⟨κ, hκ, hblind⟩ := hmdF k v f.n c (IwahoriForms.chU v L) p _ _ hc hpc hCu.1 hM W0.1
  have hj : ∀ x : GL (Fin f.n) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k f.n).jF v x).2.1
  obtain ⟨C, hC⟩ := hcf.bdd
  have hne : co c 0 p ≠ 0 := (hco4 k f.n c (BoundedContinuousFunction.ofNormedAddCommGroup p hpc C hC) hc hCu).2
    (fun h => hcf.ne (by
      have := congrArg (fun ψ : AdelicBoundedContinuous k f.n => (ψ : G k f.n → ℂ)) h
      exact this))
  obtain ⟨h₀, hh₀⟩ := Function.ne_iff.1 hne
  have hκ0 : κ h₀ ≠ 0 := by
    intro e
    apply hh₀
    rw [hκ h₀, e, mul_zero]; rfl
  set h := h₀ * finitePlaceEmbedding v (gv v h₀)⁻¹ with hh
  have hv1 : gv v h = 1 := by rw [hh, map_mul, hj, mul_inv_cancel]
  have hκh : κ h ≠ 0 := by rw [hh, hblind]; exact hκ0
  have e1 : co c 0 (aJ v μ p) h = PrincipalSeriesWhittakerFunction v c F 1 * κ h := by
    rw [hμ, W0.2.2.2.2.2.2 μ |>.2]
    unfold aJ
    rw [hcoL k f.n c 0 _ p hpc, act_mapDomain_eq_linearCombination, act_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, smul_eq_mul, hκ, map_mul, hv1, hj, hblind]; ring
  have hφ0 : aJ v μ p ≠ 0 := by
    intro e
    have z : co c 0 (0 : G k f.n → ℂ) = 0 := by
      have := hcoL k f.n c 0 0 p hpc
      have a0 : ∀ Ψ : G k f.n → ℂ, WhittakerRays.act (0 : G k f.n →₀ ℂ) Ψ = 0 := fun Ψ => by
        funext g; unfold WhittakerRays.act; simp
      rwa [a0, a0] at this
    rw [e, z] at e1
    exact mul_ne_zero hW hκh e1.symm
  have hsp : aJ v μ p ∈ spn {v} p := by
    have : aJ v μ p = ∑ i ∈ μ.support, μ i • fun g => p (g * finitePlaceEmbedding v i) := by
      funext g; unfold aJ; rw [act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]; rfl
    rw [this]
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finitePlaceEmbedding v x, ⟨((hcmp k f.n).jF v x).1, fun u hu => ?_⟩, rfl⟩)
    exact ((hcmp k f.n).jF v x).2.2 u (by simpa using hu)
  refine ⟨aJ v μ p, hsp, hclsp k f p _ {v} hCl hsp hφ0, fun m hm => ?_⟩
  rw [hμ] at hm
  have h3 : WhittakerRays.act (conv m μ) (E0 v t₁ (IwahoriForms.chU v L)) = 0 := by
    have := actConv (MonoidHom.id _) m μ (E0 v t₁ (IwahoriForms.chU v L))
    rw [mapId, mapId, mapId] at this
    rw [this]; exact hm
  have := hrel _ h3
  unfold aJ at this ⊢
  rw [← actConv]; exact this

end GeneralLinearForms.Proofs₂.UnramifiedVectorLemma
