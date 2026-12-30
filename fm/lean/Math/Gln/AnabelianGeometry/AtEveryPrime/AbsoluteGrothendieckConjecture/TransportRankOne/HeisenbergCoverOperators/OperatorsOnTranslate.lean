import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.OperatorsOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.PowersAndCommutators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.DimensionsOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ConjugationOperator

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.Tra

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem groupElementOperatorsExist_holds_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hCL : ClassesOfPointAtEveryPrime p) (hSec : TwistedActionsDiscIdentityAtEveryPrime p)
    (hPairStatement : TransportsAndPairsExistAtEveryPrime p) (hTRA : TransportedActionAtEveryPrime p) (hS : TorsionTranslationRingHom p) : groupElementOperatorsExistAtEveryPrime p := by
  classical
  intro X M z k i0 l0 k' M' ψ v π hcov
  obtain ⟨-, -, -, -, hF', hV, hψ, -, hinv, -, -, hπ⟩ := hcov
  have hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ) := ⟨k, fun i => hψ _⟩
  obtain ⟨J, hJ⟩ : ∃ J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC,
      ∀ f, J f = res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p f) :=
    ⟨translateRestrictionHom hS z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) hζ, fun _ => rfl⟩
  have hH : ∀ f, Hol (fun a => z.β (π a)) (J f) := fun f => by
    rw [hJ]; exact hol_translateRestrictionHom_atEveryPrime hFun hS z π hζ f
  have hδ : deltaRowOnTranslateAtEveryPrime p z π ψ = fun r => J (th p (delAtEveryPrime p M' r) - 1) := funext fun r => by
    rw [map_sub, map_one, hJ]; rfl
  have h1 := fun g (hg : g ∈ M.V) => conjugation_operator_on_translate_atEveryPrime hEx hFun hO hCL hSec hPairStatement hTRA hS z π ψ hF' hV hψ hinv hπ hζ J hJ hg
  have h2 : ∀ g, ∃ Φ' : Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h), g ∈ M.V →
      conjugationFoxMatrixAtEveryPrime M' g * Φ' = 1 ∧ Φ' * conjugationFoxMatrixAtEveryPrime M' g = 1 := fun g => by
    by_cases hg : g ∈ M.V
    · exact (h1 g hg).1.imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hg⟩
  choose Φ' hΦ' using h2
  obtain ⟨-, -, act, c, up, U, -, hD⟩ : ∃ (_ : PtAtEveryPrime M') (_ : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (act : _) (c : _)
      (up : _) (U : _), True ∧ DataAtEveryPrime p M' act c up U := by
    obtain ⟨z', ι, act, c, up, U, hD, -⟩ := exists_extended_forms_beta_eq_pullback_atEveryPrime hEx z k' π hV hπ
    exact ⟨z', ι, act, c, up, U, trivial, hD⟩
  rw [hδ]
  refine ⟨fun g => (conjugationFoxMatrixAtEveryPrime M' g).map J, fun g => (Φ' g).map J, fun g hg => ⟨?_, ?_, (h1 g hg).2.1,
    fun r r' => ⟨hH _, hH _, fun n => ?_⟩, (h1 g hg).2.2.2⟩, fun g hg g' hg' => ⟨0, ?_⟩,
    fun g hg => ⟨fun r => J (M'.D g r), ?_⟩⟩
  · rw [← Matrix.map_mul, (hΦ' g hg).1, Matrix.map_one _ (map_zero J) (map_one J)]
  · rw [← Matrix.map_mul, (hΦ' g hg).2, Matrix.map_one _ (map_zero J) (map_one J)]
  · show PowerSeries.coeff n (J (conjugationFoxMatrixAtEveryPrime M' g r r')) ∈ _
    rw [hJ]
    exact coeff_onS_pullback_mem_FF_atEveryPrime z π _ n
  · rw [vecMulVec_zero_left, sub_zero]
    refine Matrix.ext fun i r => ?_
    have h3 := congrFun ((h1 g hg).2.2.1 _ ((mem_iff_conj_mem_of_isModPowerKernel_atEveryPrime hV hg' _).1 (M'.b r).2)) i
    rw [show g * (g' * (M'.b r : X.F) * g'⁻¹) * g⁻¹ = g * g' * (M'.b r : X.F) * (g * g')⁻¹ by group] at h3
    exact h3
  · have h4 : J (th p (M'.ab g)) = PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g)) := by
      rw [hJ, hπ g hg]
      exact translateRes_th_eq_C_mul_exp z.G.io _ hS hζ ψ ⟨k, hψ⟩ (fun _ => rfl) (onZ_th_eq_expSeries_atEveryPrime hFun z π) _
    refine Matrix.ext fun i r => ?_
    show J (conjugationFoxMatrixAtEveryPrime M' g i r) = _
    rw [← h4, Phi_in_atEveryPrime M' hD hg, Matrix.sub_apply, map_sub J]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, map_mul, apply_ite J, map_zero]

theorem coverOperatorsImplication_of_descent_of_memKer_atEveryPrime (hDe : weightFormsDescendAtEveryPrime p) (hKE : eigensectionMemKerOnTranslateAtEveryPrime p) : HeisenbergOperatorsReductionAtEveryPrime p :=
  fun hEx hFun hO hCL hU hSec hIso hPairStatement hTRA hS hHEI => coverOperatorsImplication_of_three_parts_atEveryPrime hDe hKE
    (generatorOperatorsExist_of_groupElement_atEveryPrime (groupElementOperatorsExist_holds_atEveryPrime hEx hFun hO hCL hSec hPairStatement hTRA hS)) hEx hFun hO hCL hU hSec hIso hPairStatement hTRA hS hHEI

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
