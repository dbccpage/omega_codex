import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.CommonLine
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.AbsoluteBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section

open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.LoneResidue in
theorem ArtinGalois.MeanValueTheory.lineMove_holds : ArtinGalois.MeanValueTheory.InactivePieceFirstReduction := by
  rintro hT hk h61 h63
  obtain ⟨hapi, -, -, hsh, -, hE, -⟩ := id hT
  intro c
  obtain ⟨C61, h61⟩ := h61 c
  obtain ⟨C', e₀, h63⟩ := h63 c
  refine ⟨e₀, fun e₁ he => ⟨0, fun e₂ _ => ?_⟩⟩
  obtain ⟨N₀, h63⟩ := h63 e₁ he
  refine ⟨N₀, fun B W hN hAx nB => ?_⟩
  obtain ⟨hR, hS⟩ := h63 B W hN hAx nB
  obtain ⟨K₁, T₁, -, hR⟩ := hR
  obtain ⟨K₂, T₂, -, hS⟩ := hS 1 one_pos
  obtain ⟨K₃, T₃, -, hw⟩ := (h61 B W hAx).2 1 one_pos
  obtain ⟨hF, hFb⟩ := ArtinGalois.FactorConvergenceClaims.fAbs_holds hT B c W hAx
  obtain ⟨K₆, T₆, -, hFb⟩ := hFb 1 one_pos
  obtain ⟨T₄, hsm⟩ := exists_small_of_large_parameter W c
  obtain ⟨T₅, hkf⟩ := finite_KPool_of_large_T W hAx hapi.2.2.2.2.2.1
  refine ⟨1, max 1 (max (max T₁ T₂) (max T₃ (max T₄ (max T₅ T₆)))), one_pos, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := hi
  intro M hM a₀ n r med lg hlegs m _ d hv
  obtain ⟨hr, hlen, ha₀, hmed, hlg⟩ := hlegs
  have hs := hsm i h4
  have hT' : (0 : ℝ) < W.T i := lt_of_lt_of_le one_pos h0
  obtain ⟨KE, hE⟩ := (hE B c W hAx nB).1
  have X : Ctx W c i e₁ M a₀ med lg :=
    { api := hapi
      ax := hAx
      sm := hs
      pfB := ⟨_, fun α hα ξ hξ ξ₁ hξ₁ => (((hS i h2 M hM α hα).1 ξ hξ).1 ξ₁ hξ₁).1⟩
      srcB := ⟨_, fun α hα ξ hξ => (((hS i h2 M hM α hα).2 a₀ ha₀).1 ξ hξ).1⟩
      regB := ⟨_, fun α ξ hα hξ => ⟨(hR i h1 α ξ hα hξ).1, (hR i h1 α ξ hα hξ).2 a₀ ha₀⟩⟩
      wtB := ⟨_, fun ξ hξ => (hw i h3 M hM ξ hξ).1⟩
      a0B := a0_bound hAx.pl (hE i a₀ ha₀.1)
      fin := by
        refine ⟨((supp_fin hapi.1 hAx.pl (W.T i ^ e₁)).union ((supp_fin hapi.1 hAx.pl (W.X i ^ (1 / 2 : ℝ))).union
          (supp_fin hapi.1 hAx.pl (W.X i ^ c.A)))).toFinset, fun p hp => ?_⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hp
        refine ⟨ha₀.2 p hp.1, fun k => ?_, fun k => ?_⟩
        · by_contra h
          exact absurd (((hmed (med k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)).2 p h).2) (not_le.2 hp.2.1)
        · by_contra h
          exact absurd (((hlg k).2 p h).2) (not_le.2 hp.2.2)
      admissibleKindsFinite := hkf i h5 hs M
      T1 := hT' }
  exact ArtinGaloisProofs.IdleVariableShift.term_eq_termAt_commonLine e₂ X hk hsh hv (fun j κ κ₁ => hF j κ κ₁)
    ⟨_, fun γ ξ ξ₁ x x₁ a b g => (hFb i h6 γ ξ ξ₁ x x₁ a b g).2⟩
