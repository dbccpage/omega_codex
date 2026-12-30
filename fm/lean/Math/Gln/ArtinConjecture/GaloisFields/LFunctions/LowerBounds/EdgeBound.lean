import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart03
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.ContinuationOnEdge
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.EdgeExponents
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section

theorem ArtinGalois.PW.brumleyBoundOfUniformComparison_holds : ArtinGalois.PW.BrumleyBoundOfUniformComparison := by
  unfold ArtinGalois.PW.BrumleyBoundOfUniformComparison ArtinGalois.PW.BrumleyBoundOfContinuation ArtinGalois.PW.BrumleyBoundImaginaryAxis
  intro hL _hb _hMS hSubgroupTreeOfCharts _hMSfix _hBTZ _hHT hBr _hL1D _hOne _hCompTw _hCondDict k k' L K _ _ _ _ hS T hBF
  obtain ⟨a, ε, r, hIsL⟩ := hSubgroupTreeOfCharts.llc.2.2.1
  refine ⟨0, fun A _ => ?_⟩
  let gc₀ : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨0, 0, fun _ => 0, ∅, 0, 0⟩
  obtain ⟨B, hB⟩ := hL k k' L K hS T gc₀ hBF a ε r hIsL (2 * A + 1)
  obtain ⟨Abr, cbr, hc, hBr'⟩ := hBr a ε r hIsL k (2 * A + 1)
  refine ⟨max Abr 0 + max B 0 + 1, by linarith [le_max_right Abr 0, le_max_right B 0], ?_⟩
  intro C₁ Tw n gc D W c
  obtain ⟨K₁, hK₁, hK⟩ := hB Tw n
  refine ⟨K₁ * cbr, mul_pos hK₁ hc, ?_⟩
  intro π π' hπ hπ' t
  have hR : c.R = 2 * A + 1 := rfl
  rw [hR] at hπ hπ'
  obtain ⟨g, ⟨hgd, hgD⟩, η, E, hRS, hFin, hlink⟩ := hK π π' hπ hπ'
  have hbr := hBr' π.out.1 π'.out.1 η E π.out.2 π'.out.2 hπ hπ' hRS hFin t
  have hr1 : 1 ≤ (ArtinGalois.PW.base T).rank π := π.out.1.pos
  have hDDe : W.DD π π' (t * I) = ArtinGalois.PW.DDc (ArtinGalois.PW.base T) (ArtinGalois.PW.PlacesOfRealSubfield Tw) π π' (t * I) := rfl
  have hDD := ArtinGaloisProofs.EdgeLowerBound.continuationOnEdge_eq_ite (ArtinGalois.PW.base T) (ArtinGalois.PW.PlacesOfRealSubfield Tw) π π' g hgd (fun z hz => hgD z hz) hr1 (t * I)
    (by simp)
  have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hlow : ‖g (t * I)‖ / (1 + |t|) ≤ ‖W.DD π π' (t * I)‖ := by
    rw [hDDe, hDD]
    split_ifs
    · rw [norm_div]
      have hn : ‖(t : ℂ) * I + 1‖ ≤ 1 + |t| := by
        calc ‖(t : ℂ) * I + 1‖ ≤ ‖(t : ℂ) * I‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 1 + |t| := by simp [add_comm]
      have hpos : 0 < ‖(t : ℂ) * I + 1‖ := by
        rw [norm_pos_iff]
        intro h
        have := congrArg Complex.re h
        simp at this
      exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hn
    · exact div_le_self (norm_nonneg _) (by linarith [abs_nonneg t])
  have hC : c.C = max Abr 0 + max B 0 + 1 := rfl
  rw [hC]
  exact (ArtinGaloisProofs.EdgeLowerBound.core _ _ t Abr B K₁ cbr _ _ (ArtinGaloisProofs.EdgeLowerBound.cond_one_le π.out.1)
    (ArtinGaloisProofs.EdgeLowerBound.cond_one_le π'.out.1) hK₁ hc hbr (hlink t)).trans hlow
