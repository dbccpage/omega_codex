import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalDuality.WeilDeligneDual
set_option autoImplicit false
open NumberField Filter

namespace ArtinGaloisProofs.LocalDualCompatibility

theorem genLoc (hL : ArtinGalois.ZZ.Lent) : ArtinGalois.ZZ.GenLoc := by
  intro F _ _ n ρ v σ hc hloc
  obtain ⟨a, ε, r, h⟩ := hL.2.2.2.1.1.2.2.1
  obtain ⟨φ, hφ⟩ := ((hL.1.1.2.2 a ε r h).1 F n ρ hc).2.1
  exact (AutomorphicRepMainTheorems.conductors.2.2 a ε r h F n ρ φ hc hφ.1).1 v σ hloc

theorem dualLoc (hL : ArtinGalois.ZZ.Lent) : ArtinGalois.ZZ.DualLoc := by
  intro a ε r hr F _ _ n ρ ρ' φ φ' hc hc' hu hu' hR hR' hS v
  have kit := AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1
  obtain ⟨k, hk, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨π, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε r hr k F σ n).1 ρ hc
  obtain ⟨π₂, L₂⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε r hr k F σ n).1 ρ' hc'
  have hpu : π.Unitary := L.uni.1 hu
  have hpu2 : π₂.Unitary := L₂.uni.1 hu'
  classical
  let b : RamanujanSelberg.Pl F → Multiset ℂ := fun w =>
    if hw : ∃ c, ρ.HasSatakeParameters w c ∧ ρ'.HasSatakeParameters w (c.map (·⁻¹)) then Classical.choose hw else 0
  have hb : ∀ w, (∃ c, ρ.HasSatakeParameters w c ∧ ρ'.HasSatakeParameters w (c.map (·⁻¹))) → ρ.HasSatakeParameters w (b w) ∧ ρ'.HasSatakeParameters w ((b w).map (·⁻¹)) := by
    intro w hw
    simp only [b, dif_pos hw]
    exact Classical.choose_spec hw
  have hC : CompletedLFunctionResults.Contra ρ ρ' 0 := by
    refine ⟨b, hS.mono fun w hw => (hb w hw).1, hS.mono fun w hw => ?_⟩
    have e : CompletedLFunctionResults.contra 0 b w = (b w).map (·⁻¹) := by
      simp [CompletedLFunctionResults.contra]
    show ρ'.HasSatakeParameters w (CompletedLFunctionResults.contra 0 b w)
    rw [e]
    exact (hb w hw).2
  have hDu : RankinSelbergTheory.Du π π₂ 0 := ((CompletedLFunctionTheory.cD kit a ε r hr k F σ n n ρ ρ' π π₂ L L₂ hpu hpu2 0).1).1 hC
  obtain ⟨hn, he⟩ := hDu
  have e2 : π₂ = π.dual := by simpa [AutomorphicRepresentationsGL.twAbs_zero] using he
  subst e2
  have hF : AutomorphicRepComparison.FamPar σ φ (AutomorphicRepComparison.famC π) := (L.rc φ).1 hR
  have hF' : AutomorphicRepComparison.FamPar σ φ' (AutomorphicRepComparison.famC π.dual) := (L₂.rc φ').1 hR'
  rw [((CompletedLFunctionTheory.duD kit.sch k).2.1 n π).1] at hF'
  obtain ⟨χ, hχ⟩ := (hL.2.2.2.2.2.2.1.2.2.1 F).2.1 n φ
  have hχF : AutomorphicRepComparison.FamPar σ χ (CompletedLFunctionTheory.dualF (AutomorphicRepComparison.famC π)) := (CompletedLFunctionTheory.finiteFactors_statement_holds kit k F σ n φ _ hF).1 χ hχ
  have hiso : χ.Iso φ' := ((CompletedLFunctionTheory.finiteFactors_statement_holds kit k F σ n χ _ hχF).2.1 φ').2 hF'
  exact wd_dual_iso (hχ.1 v) (hiso.1 v)

end ArtinGaloisProofs.LocalDualCompatibility

theorem ArtinGalois.ZZ.dualLocN_holds : ArtinGalois.ZZ.DualLocN := fun hL => ArtinGaloisProofs.LocalDualCompatibility.dualLoc hL

theorem ArtinGalois.ZZ.genLocN_holds : ArtinGalois.ZZ.GenLocN := fun hL => ArtinGaloisProofs.LocalDualCompatibility.genLoc hL
