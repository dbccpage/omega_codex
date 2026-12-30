import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.FiberSum
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Expansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly
open ArtinGaloisProofs.LoneResidue (Ctx Sm exists_small_of_large_parameter finite_KPool_of_large_T)

theorem collapse : Collapse := by
  rintro ⟨hapi, -, hcut, -, -, hE, -⟩ h61 h63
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
  obtain ⟨T₄, hsm⟩ := exists_small_of_large_parameter W c
  obtain ⟨T₅, hkf⟩ := finite_KPool_of_large_T W hAx hapi.2.2.2.2.2.1
  refine ⟨1, max 1 (max (max T₁ T₂) (max T₃ (max T₄ T₅))), one_pos, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4, h5⟩ := hi
  intro M hM a₀ n r med lg hlegs m _
  obtain ⟨hr, hlen, ha₀, hmed, hlg⟩ := hlegs
  have hs := hsm i h4
  have hT : (0 : ℝ) < W.T i := lt_of_lt_of_le one_pos h0
  obtain ⟨KE, hE⟩ := (hE B c W hAx nB).1
  have X : Ctx W c i e₁ M a₀ med lg :=
    { api := hapi
      ax := hAx
      sm := hs
      pfB := ⟨_, fun α hα ξ hξ ξ₁ hξ₁ => (((hS i h2 M hM α hα).1 ξ hξ).1 ξ₁ hξ₁).1⟩
      srcB := ⟨_, fun α hα ξ hξ => (((hS i h2 M hM α hα).2 a₀ ha₀).1 ξ hξ).1⟩
      regB := ⟨_, fun α ξ hα hξ => ⟨(hR i h1 α ξ hα hξ).1, (hR i h1 α ξ hα hξ).2 a₀ ha₀⟩⟩
      wtB := ⟨_, fun ξ hξ => (hw i h3 M hM ξ hξ).1⟩
      a0B := a0_bound' hAx.pl (hE i a₀ ha₀.1)
      fin := by
        refine ⟨((supp_fin' hapi.1 hAx.pl (W.T i ^ e₁)).union ((supp_fin' hapi.1 hAx.pl (W.X i ^ (1 / 2 : ℝ))).union
          (supp_fin' hapi.1 hAx.pl (W.X i ^ c.A)))).toFinset, fun p hp => ?_⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hp
        refine ⟨ha₀.2 p hp.1, fun k => ?_, fun k => ?_⟩
        · by_contra h
          exact absurd (((hmed (med k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)).2 p h).2) (not_le.2 hp.2.1)
        · by_contra h
          exact absurd (((hlg k).2 p h).2) (not_le.2 hp.2.2)
      admissibleKindsFinite := hkf i h5 hs M
      T1 := hT }
  rw [sum_valid_diagrams_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← fiber_eq X hcut e₂ s g]
  simp only [Finset.mul_sum]

theorem expansion_assembly : ExpansionOfCollapseGroup := by
  intro hC hG
  unfold MeanValueTheory.ExpandB
  intro ht h61 h63
  unfold MeanValueIntermediateSteps.ExpandB
  intro c
  obtain ⟨f₁, hf₁⟩ := hC ht h61 h63 c
  obtain ⟨g₁, hg₁⟩ := hG ht h61 h63 c
  refine ⟨max f₁ g₁, fun e₁ he₁ => ?_⟩
  obtain ⟨f₂, hf₂⟩ := hf₁ e₁ (le_trans (le_max_left _ _) he₁)
  obtain ⟨g₂, hg₂⟩ := hg₁ e₁ (le_trans (le_max_right _ _) he₁)
  refine ⟨max f₂ g₂, fun e₂ he₂ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hf₂ e₂ (le_trans (le_max_left _ _) he₂)
  obtain ⟨N₂, hN₂⟩ := hg₂ e₂ (le_trans (le_max_right _ _) he₂)
  refine ⟨max N₁ N₂, fun B W hN hAx nB => ?_⟩
  obtain ⟨K₁, T₁, -, h1⟩ := hN₁ B W (le_trans (le_max_left _ _) hN) hAx nB
  obtain ⟨K₂, T₂, -, h2⟩ := hN₂ B W (le_trans (le_max_right _ _) hN) hAx nB
  refine ⟨1, max T₁ T₂, one_pos, fun i hi => ?_⟩
  intro M hM a₀ n r med lg hL
  have hCi := h1 i (le_trans (le_max_left _ _) hi) M hM a₀ n r med lg hL
  have hGi := h2 i (le_trans (le_max_right _ _) hi) M hM a₀ n r med lg hL
  have e1 : main' W c i e₂ M a₀ (List.ofFn med) lg = ∑ s : Finset (Fin r), (-1) ^ s.card * ReplacedLegsSummand W c i e₂ M a₀ med lg s := rfl
  rw [e1]
  simp_rw [hGi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hCi m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

end ArtinGaloisProofs.ExpansionCollapse

theorem ArtinGalois.ExpansionCollapseAssembly.collapse_holds : ArtinGalois.ExpansionCollapseAssembly.Collapse := ArtinGaloisProofs.ExpansionCollapse.collapse

theorem ArtinGalois.ExpansionCollapseAssembly.xAsm_holds : ArtinGalois.ExpansionCollapseAssembly.ExpansionOfCollapseGroup := ArtinGaloisProofs.ExpansionCollapse.expansion_assembly
