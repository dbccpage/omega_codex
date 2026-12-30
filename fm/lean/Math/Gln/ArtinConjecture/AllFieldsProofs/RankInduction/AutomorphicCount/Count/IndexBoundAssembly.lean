import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.GroupExistence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PadicDataExistence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportFiniteRank
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportStability
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportForward
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportBackward
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.OperatorExistence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportEigenvectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenvectorSpan
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportInverse
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportIndex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.PadicCount
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem congruentEigenvectorBound_of (hG : GrpExD) (hP : PadExD) (hR : FiniteDoubleCosets) (hS : StabilisersTrivial) (hF : ForwardPadicTransport) (hB : PadicFormsFromClassical) (hO : HeckeOperatorExistence₂)
    (hE0 : PadicEigenformExistence) (hFl : FieldD) (hSp : PadicEigenformsSpan) (hBk : CongruentEigenformsBackwardTransport) (hIx : CongruenceIndexIsPrimePower) : CongruentEigenvectorBound := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hA hC hD hH hSD hx h₁ m m' θ hm hmm hθ hθ'
  obtain ⟨G⟩ := hG k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD
  obtain ⟨P⟩ := hP k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hC hD G
  have hfin : ∀ (a : ℕ) (χ : GLv (Fin (2 * n + 1)) w₁ → AutomorphyLiftingStatement.Ql p),
      FiniteDimensional (AutomorphyLiftingStatement.Ql p) (ArtinGaloisProofs.UnitaryCountDimensionReduction.PFs G.j (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range G.U' P.τ
        (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) a) χ) := fun a χ => by
    obtain ⟨R, hR'⟩ := hR k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G a
    exact ArtinGaloisProofs.UnitaryCountDimensionReduction.finiteDimensional_padicFormsSubmodule _ _ _ _ _ χ R hR'
  have hle : Submodule.span (AutomorphyLiftingStatement.Ql p) (P.Tr '' LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤) ≤
      ArtinGaloisProofs.UnitaryCountDimensionReduction.PFs G.j (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m)
        (fun u => ι.symm (θ u)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hF k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G P m θ y hy
  have hFD : FiniteDimensional ℂ (Submodule.span ℂ (LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤)) := by
    have := hfin m (fun u => ι.symm (θ u))
    exact ArtinGaloisProofs.UnitaryCountDimensionReduction.semi_fin ι.symm P.Tr P.inj _ (Submodule.finiteDimensional_of_le hle)
  refine ⟨hFD, fun I hI => ?_⟩
  have hop : ∀ b : {b // b ∈ I}, ∃ (J : Finset (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (s : AutomorphyLiftingStatement.Ql p), IsIntegralHeckeOperatorData P b.1 J s :=
    fun b => hO k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G P b.1 (hI b.1 b.2)
  choose J s hJs using hop
  have hOPS : ∀ b : {b // b ∈ I}, OkD (n := n) p W₀ w₁ b.1 ∧ IsIntegralHeckeOperatorData P b.1 (J b) (s b) := fun b => ⟨hI b.1 b.2, hJs b⟩
  obtain ⟨f₀, hf₀, hf₀0, hc₀⟩ := hE0 hF k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD hH G P I J s hOPS
  obtain ⟨E, hEf, hPE, hθO, hc₀O⟩ := hFl k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G P m m' θ hm hmm hθ hθ' I J s
    hOPS (hR k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G 2) ⟨f₀, hf₀, hf₀0, hc₀⟩
  have hp₁ : (p : 𝓞 k) ∈ w₁.asIdeal := hx.2.2.2.2.2.2.1
  have key := ArtinGaloisProofs.UnitaryCountDimensionReduction.absG hA E hEf G.D (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).range G.U'
    (fun u hu => ((G.hU' u).1 hu).1) P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2)
    (fun u => ι.symm (θ u)) J s f₀ (fun b => nvD (n := n) p ι κ W₀ b.1 (baseHeckeEigenvalue W₀ σ₀ b.1))
    (ArtinGaloisProofs.UnitaryCountDimensionReduction.congruenceSubgroup_antitone₅ w₁ (2 * n + 1) hmm) (ArtinGaloisProofs.UnitaryCountDimensionReduction.congruenceSubgroup_antitone₅ w₁ (2 * n + 1) hm)
    (fun g hg a ha => ArtinGaloisProofs.UnitaryCountDimensionReduction.conj_mem_congruenceSubgroup₂ w₁ (2 * n + 1) m' g (ArtinGaloisProofs.UnitaryCountDimensionReduction.Km_le_Kw w₁ (2 * n + 1) 2 hg) a ha)
    (hIx k w₁ (2 * n + 1) p hp₁ m' (by omega))
    (fun u hu r c => ArtinGaloisProofs.UnitaryCountDimensionReduction.mem_integers_of_le₂ hPE (P.intJ u hu r c))
    (fun u hu r c => ArtinGaloisProofs.UnitaryCountDimensionReduction.mem_integers_of_le₂ hPE (P.intU u hu r c))
    (fun a ha b hb => by simp only [hθ a ha b hb, map_mul])
    (fun a ha => by simp only [hθ' a ha, map_one]) hθO
    (hR k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G 2)
    (hS k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G)
    (fun b => (hJs b).2.1) (fun b g hg r c => ArtinGaloisProofs.UnitaryCountDimensionReduction.mem_integers_of_le₂ hPE ((hJs b).2.2.1 g hg r c))
    (fun f hf => hSp hF hB k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD hH hSD G P m' (by omega) I J s hOPS f hf)
    hf₀ hf₀0 hc₀ hc₀O
  exact key.trans (hBk hF hB k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hx h₁ hD G P m m' θ hm hmm hθ hθ' I J s hOPS hFD)

theorem congruentEigenvectorBound_holds' : CongruentEigenvectorBound :=
  congruentEigenvectorBound_of grpExD_holds padExD_holds finiteDoubleCosets_holds stabilisersTrivial_holds forwardPadicTransport_holds padicFormsFromClassical_holds heckeOperatorExistence_holds padicEigenformExistence_holds
    fieldD_holds padicEigenformsSpan_holds congruentEigenformsBackwardTransport_holds congruenceIndexIsPrimePower_holds

end ArtinAllFieldsProofs.EligibleFormCount.Count
