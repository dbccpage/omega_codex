import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.CuspPreservingSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sectionKeepingCuspClasses_holds_atEveryPrime : SectionKeepingCuspClassesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC k z D g' n' α' β' y hD hM hz hy hKS hPer
  have hG := hC.1
  have hp : 2 ≤ p := hG.1
  have hPF : ProP p F := hG.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  obtain ⟨H1, h, f, ρ1, hH1o, hTw, hA1⟩ := exists_twistOn_normalising_section p ρ hPF hA D hD hKS
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hPD : ProP p D := prop_sub p hPF D
  obtain ⟨hmax, -, -⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp D g' n' α' β' y hPD hM
  choose Hs hHso hHs0 hHsk using fun s => (hz s).2
  refine ⟨H1, h, f, ρ1, hH1o, hTw, hA1, fun e => ?_⟩
  have hH'o : IsOpen ((H1 ⊓ ⨅ s, Hs s : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hH1o.inter (isOpen_iInf_inertia_subgroup p Hs hHso)
  have hle : H1 ⊓ ⨅ s, Hs s ≤ H1 := inf_le_left
  have hcov : ∀ σ : ↥(H1 ⊓ ⨅ s, Hs s), ∃ c,
      ConjCyc (y c) ((ρ1.comp (Subgroup.inclusion hle)) σ (y e)) := by
    intro σ
    obtain ⟨s, u, hsu⟩ := hy e
    let σ1 : H1 := ⟨σ, hle σ.2⟩
    let σ0 : H0 := ⟨σ, h σ1.2⟩
    have hσs : (σ0 : padicInertiaSubgroup p) ∈ Hs s :=
      Subgroup.mem_iInf.1 ((inf_le_right : H1 ⊓ ⨅ s, Hs s ≤ ⨅ s, Hs s) σ.2) s
    obtain ⟨t, ht⟩ := hHsk s σ0 hσs
    have h1 : (y e : F) ∈ Cyc (u * z s * u⁻¹) := hsu ▸ grp_self (y e : F)
    have h2 := map_mem_cyc_map ((ρ σ0 : MulAut F) : F →* F) (continuous_action_mulAut p hA σ0) h1
    have h2' : ρ σ0 (y e : F) ∈ Cyc (ρ σ0 u * ρ σ0 (z s) * (ρ σ0 u)⁻¹) := by
      simpa [map_mul, map_inv] using h2
    have h3 : Cyc (ρ σ0 u * ρ σ0 (z s) * (ρ σ0 u)⁻¹) =
        Cyc (ρ σ0 u * (t * z s * t⁻¹) * (ρ σ0 u)⁻¹) := cyc_conj_eq_cyc_conj _ ht
    have h4 := conj_mem_cyc_conj_of_mem₂ (f σ1) (h3 ▸ h2')
    have h5 : ((ρ1 σ1 (y e) : D) : F) ∈ Cusp z := by
      refine ⟨s, f σ1 * ρ σ0 u * t, ?_⟩
      rw [hTw.2.2 σ1 (y e)]
      have e5 : f σ1 * (ρ σ0 u * (t * z s * t⁻¹) * (ρ σ0 u)⁻¹) * (f σ1)⁻¹ =
          f σ1 * ρ σ0 u * t * z s * (f σ1 * ρ σ0 u * t)⁻¹ := by group
      rw [← e5]
      exact h4
    obtain ⟨c, v, hcv⟩ := hPer _ h5
    have hm := maxCyc_action p hA1 σ1 (hmax e)
    exact ⟨c, v, le_antisymm (cyc_le_cyc_of_mem hcv) (hm.2 _ (cyc_le_cyc_of_mem hcv))⟩
  obtain ⟨H, hHo, hHH', hH⟩ := exists_open_stabiliser_conjCyc p hH'o (continuous_action_comp_inclusion p ρ1 hA1 hle) (hmax e) y hcov
  exact ⟨H, hHo, hHH'.trans hle, fun σ hσ => hH ⟨σ, hHH' hσ⟩ hσ⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
