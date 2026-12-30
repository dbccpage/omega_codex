import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.TorusComponentBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.MaximalCompact
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.St_f1 → AdicCompletionProperMeasure → St_lcF2 := by
  intro hB _ hI hF hL k _ _ v μ hμ
  obtain ⟨hP, -, hL2⟩ := hL k v
  obtain ⟨h0, hs, hi⟩ := hL2 μ hμ
  have hb : AdeleComponentProperties k := hB.bas k
  have nle : ∀ x : v.adicCompletion k, Valued.v x ≤ 1 → ‖x‖ ≤ 1 := fun x hx => (hb.nrm v x).1.2 hx
  have hbn : ∀ n, ∀ κ ∈ KO v n, HasEntriesBoundedBy 1 κ := fun n κ hκ a b =>
    ⟨nle _ (GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.1 hκ a b).1, nle _ (GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.1 hκ a b).2⟩
  refine ⟨hμ, h0, hs, ⟨2, hi⟩, fun n => ⟨(hF k v n).2.1, fun κ hκ => ⟨hbn n κ hκ, ?_, ?_⟩⟩, fun n g C hg => ?_,
    fun n Ψ hΨ => ?_, fun i l Ψ hΨ => ?_⟩
  · have := ((hb.nrm v _).2.1 0).1 (GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.valued_det_integralGL hb v κ hκ)
    simpa using this
  · exact GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.2 fun a b =>
      ⟨(GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.1 hκ b a).2, (GeneralLinearForms.Proofs₂.IntegralGroupCriterion.mem_maximalCompact_iff_valued_le_one.1 hκ b a).1⟩
  · obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
    obtain ⟨l, ⟨y, x, hy, hx, he⟩, -⟩ := hI k v n ϖ hϖ g
    exact ⟨y, fun j => ϖ ^ l j, x, hy, hx, he, bound g y x _ C hg hy (hbn n x hx) he⟩
  · have hU := uniformlyLocallyConstant_of_aux hΨ.1 hΨ.2
    refine ⟨hΨ.1.continuous, decay hU, isLocallyConstant_and_hasCompactSupport_of_ul (ul_comp_transpose hU), fun κ hκ => isLocallyConstant_and_hasCompactSupport_of_ul (ul_lt_of_bn_one hU κ (hbn n κ hκ)), ?_⟩
    obtain ⟨ε, e0, e1, hε⟩ := exists_lt_eq_self_near_one_of_ul hU
    obtain ⟨J, hJ, hJo, hJK, -⟩ := (hF k v n).2.2 ε e0 e1
    exact fd (KO v n) J (hF k v n).2.1 hJo fun g hg => hε g (hbn n g (hJK hg)) ((hJ g).1 hg)
  · obtain ⟨N, A, D, h1, h2⟩ := blk μ (uniformlyLocallyConstant_of_aux hΨ.1 hΨ.2)
    exact ⟨N, A, D, fun r => ⟨isLocallyConstant_and_hasCompactSupport_of_ul (h1 r).1, isLocallyConstant_and_hasCompactSupport_of_ul (h1 r).2⟩, h2⟩

end GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds
