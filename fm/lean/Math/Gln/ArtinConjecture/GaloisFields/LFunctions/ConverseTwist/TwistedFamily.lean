import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTwist.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTwistedParameters

theorem main : ArtinGaloisProofs.ConverseTheoremNiceness.TwistP := by
  unfold ArtinGaloisProofs.ConverseTheoremNiceness.TwistP
  intro L2 Loc L FamilyOperationsComparison M Ops a ε r hL k _ F _ _ σ n hn S t V hTF φ hφn hsm hdet φX φ₀ hPF ρ lam hTw
  have hw : AutomorphicRepresentation.WellDefined r := (L.fn.1.2.2 a ε r hL).1
  obtain ⟨⟨-, hfl, -, -⟩, ⟨-, -, hsat, -, -, -⟩, -⟩ := L.ck
  have hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison := FamilyOperationsComparison.1
  have GE : WeilDeligneDictionary.GEx := L2.auxiliaryHypotheses₃.df.ex
  obtain ⟨ρF, lk⟩ := (L2.liftC a ε r hL k F σ n).2 hn ρ
  have hu : ρF.Unitary := lk.uni.2 hTw.1
  obtain ⟨hcf, hev, f, hfV, hf0, hsatf⟩ := (hfl F).1 n ρF lk.cusp hu
  let τ : RamanujanSelberg.Form F := ⟨n, hn, f, hcf f hfV hf0⟩
  have hRep : RepOf τ ρF := ⟨lk.cusp, hu, hev.mono fun v ⟨a, ha⟩ => ⟨a, hsatf v a ha, ha⟩⟩
  obtain ⟨φX', hpar⟩ := lk.ex
  have hr : ρF.Rec r φX' := (lk.rc φX').2 hpar
  obtain ⟨θ, hθn, hX⟩ := ex_fam hw hfl hsat hL hbr (f := τ) hRep hr
  have hOf : OfForm r τ θ := ⟨hθn, ρF, φX', hRep, hr, hX⟩
  obtain ⟨η, hten⟩ := ArtinGaloisProofs.FunctionalFamilySums.exists_tensor_family₂ hL Ops φ θ
  obtain ⟨hnη, χ, hχ, hXη⟩ := (hbr F).2.2.2 φ θ η φX (hθn ▸ φX') hPF.1 hX hten
  have hPφ := famPar_of_parFacts GE σ hPF
  have hPθ : AutomorphicRepComparison.FamPar σ (hθn ▸ φX' : AutomorphicRepresentation.Fam F θ.n) (AutomorphicRepComparison.famC ρ) := famPar_cast σ hθn φX' _ hpar
  have hPχ := (CompletedLFunctionTheory.finiteFactors_statement_holds L2.auxiliaryHypotheses₃ k F σ φ.n φX φ₀ hPφ).2.2.2 θ.n (hθn ▸ φX') (AutomorphicRepComparison.famC ρ) χ hPθ hχ
  rw [tenF_comm_family] at hPχ
  have hρ : ∀ u, LocalLanglandsCorrespondence.SmP ((AutomorphicRepComparison.famC ρ).fin u) ∧ parameterDim ((AutomorphicRepComparison.famC ρ).fin u) = n := fun u => by
    obtain ⟨v, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u
    refine ⟨(LocalLanglandsCorrespondence.uniP_of_in L2.inn L2.auxiliaryHypotheses₃.sch k ⟨⟨n, ρ⟩, hn⟩ (AutomorphicRepresentationsGL.plE σ v) hTw.1).1, ?_⟩
    exact (((GE k F σ v n).2 (φX'.fin v)).2 _ (hpar.1 v)).1
  obtain ⟨E1, E2⟩ := eulB_tenF_and_dual (AutomorphicRepComparison.famC ρ) φ₀ n (n + 1) hρ (fun u => hPF.2.2.2.2.1 u)
  have hms := RankinSelbergTheory.Main.ms k n ρ hn hTw.1
  refine ⟨τ, θ, η, hnη ▸ χ, rfl, hOf, fun v hv => ?_, hten, hXη, famPar_cast σ hnη χ _ hPχ, E1, E2, ?_⟩
  · exact unramifiedTwist_of_finParameter GE σ v hθn φX' (θ.fin v) (hX.1 v) _ (hpar.1 v) (V v) fun W' hW' =>
      hTF.2 v (ρ.loc (AutomorphicRepresentationsGL.plE σ v)) (lam (AutomorphicRepresentationsGL.plE σ v)) W' (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good ρ _)
        (hTw.2 _ (Finset.mem_map_of_mem _ hv)) hW'
  · exact expI_tenF_one _ _ (fun w a ha => hms.1 w _ ((LocalHarmonicAnalysis.parR_iff ρ w _).2 rfl) a ha)
      (fun w a ha => hms.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ w _).2 rfl) a ha) (re_small σ hPF hsm) (co_small σ hPF hsm)

end ArtinGaloisProofs.ConverseTwistedParameters
