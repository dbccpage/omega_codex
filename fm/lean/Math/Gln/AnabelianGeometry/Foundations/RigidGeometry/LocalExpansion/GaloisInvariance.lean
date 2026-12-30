import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part02
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem galoisKeepsRegularOverDisc_holds : GaloisKeepsRegularOverDisc := by
  intro l _ Ω κ F _ _ _ _ b M k τ wj tj hH σ hσ x hx P hP
  have hRa := hH.ra
  obtain ⟨hst, hsV, -⟩ := hRa.2 σ hσ
  have hs : ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
    intro c
    obtain ⟨c', h1, h2⟩ := hRa.1.cst σ hσ c
    refine ⟨c', h1, ?_⟩
    rw [b.ok.2.2.1, b.ok.2.2.1, h2, hσ.1]
  let s : ConstantPreservingAut₃ Ω F := (τ σ).inv
  have he : PreservesIntegralConstants b M.t s.σ := preservesIntegralConstants_symm (preservesIntegralConstants_of_kAut b M.t (τ σ) hs hst)
  have h : ∀ z, z ∈ M.V wj.1 ↔ s.σ.symm z ∈ M.V wj.1 := fun z => (hsV wj.1 z).symm
  have hov := ov_push_discTransport M s he wj wj.1 h P hP
  have htw : DiscTransport M he wj wj.1 h = wj := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext y
    obtain ⟨⟨a', ha'⟩, rfl⟩ := (M.rd wj.1).2.2.1 y
    have hred : M.red wj.1 a' = M.R wj.1 ⟨a', ha'⟩ := dif_pos ha'
    rw [← hred]
    have h1 := red_discTransport_mem_iff M he wj wj.1 h ((τ σ).σ a')
    have h2 : s.σ ((τ σ).σ a') = a' := by
      show (τ σ).σ.symm ((τ σ).σ a') = a'
      exact RingEquiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1.trans ((hH.fx σ hσ).2 a')
  rw [htw] at hov
  have hm := hx _ hov
  simpa [HPlace.push, ValuationSubring.mem_comap, s, ConstantPreservingAut₃.inv] using hm

end PadicSections.G.LocalCurveModels
