import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.StabilizationStep
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

theorem main : LocalZetaFunction.ScaledCharacterConductor → LocalZetaFunction.St_nrP → AdelicAnalysis.St_bas → ReductionTheory.St_mat → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → LocalZetaFunction.TwistedMeanSupport → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.CongruenceSubgroupConjugate → LocalZetaFunction.LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.WhittakerFunctionalExists := by
  intro hchr hP hb hm hnu hE hEr _ hq1 hlc _ _ _ _ _ _ _ _ _ k _ _ v n c t hc ht
  obtain ⟨r₀, h0⟩ := hEr k v n c t hc ht
  obtain ⟨ρ, hch⟩ := hchr k v c hc
  have hq := (hq1 k).1 v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hqc : ((q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have : SecondCountableTopology (v.adicCompletion k) := secondCountable_of_proper
  have : SecondCountableTopology (GL (Fin n) (v.adicCompletion k)) :=
    haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (v.adicCompletion k)) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → _))
    sc_units _
  have hcp : ∀ (r : ℤ) (J : Subgroup (GL (Fin n) (v.adicCompletion k))), IsNr v r J → IsCompact (J : Set (GL (Fin n) (v.adicCompletion k))) := by
    intro r J hJ
    obtain ⟨J₀, hJ₀, hc₀⟩ := (hE k v n).1 r
    have : J = J₀ := SetLike.ext fun y => (hJ y).trans (hJ₀ y).symm
    rwa [this]
  refine ⟨r₀, fun χ F hI hL => ?_⟩
  have hF : Continuous F := continuous_of_Lj_id (hb k) ht hL
  obtain ⟨J0, hJ0, hc0⟩ := (hE k v n).1 r₀
  obtain ⟨ν0, hν0⟩ := hnu _ n J0 hc0
  have key : ∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν →
      ((q v : ℝ) : ℂ) ^ (r * dN n) * eN v c ν F (wl n) = ((q v : ℝ) : ℂ) ^ (r₀ * dN n) * eN v c ν0 F (wl n) := by
    intro r hr J ν hJ hν
    rw [step hm hq hch hr hJ0 hν0 hJ hν (hcp r J hJ) hF (h0 r₀ le_rfl J0 ν0 hJ0 hν0 χ F hI hL),
      vol hP hb hm hnu hE hq hlc hr n J ν hJ hν, mul_left_comm, ← zpow_add₀ hqc, mul_comm]
    congr 2; ring
  refine ⟨_, key, fun hl r hr J ν hJ hν => ?_⟩
  have hw : eN v c ν F (wl n) = 0 := by
    have := key r hr J ν hJ hν
    rw [hl] at this
    exact (mul_eq_zero.1 this).resolve_left (zpow_ne_zero _ hqc)
  funext g
  by_contra hg
  obtain ⟨y, t', y', hy', hy, e⟩ := h0 r hr J ν hJ hν χ F hI hL g hg
  apply hg
  rw [e, eN_mul_right_eq_psN_mul hm hch hν (fun y hy => ((hJ y).1 hy).1) F _ hy', eN_mul_dg_mul_eq_prod_character_mul hI y t' _ hy, hw]
  simp

end GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
