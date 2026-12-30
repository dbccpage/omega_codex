import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.SatakeForm
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FixedVectorLift
open DworkFamily.St

theorem unitaryHecke_abs_imaginary {k : Fld} [NumberField k] (t : ℝ) : BaseChangeAndInduction.UH (AutomorphicRepresentationsGL.Hecke.abs k ((t : ℂ) * Complex.I)) := fun a => by
  show ‖((AutomorphicRepresentationsGL.abI a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
  simp

theorem tw_form {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π) (t : ℝ) :
    ∃ (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (ψ : RamanujanSelberg.GK k N → ℂ) (_hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g)), RamanujanSelberg.IsAdelicModelComparison e ∧
      ψ ∈ (π.twAbs ((t : ℂ) * Complex.I)).fin ∧
      (∀ w ∉ Sg, RamanujanSelberg.Sat w (fun g => ψ (e g))
        ((RamanujanSelberg.satR π w).map fun z => ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I)) * z)) ∧
      ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ F l → RamanujanSelberg.HasInfinitesimalCharacter τ (fun g => ψ (e g)) (l.map (· + (t : ℂ) * Complex.I)) := by
  have hsph := sph_off Sg F hN hA hF π hP
  obtain ⟨e, μ, D, hE, hPr, ψ0, hψ0, hne⟩ := hP
  have hU : π.Unitary := by
    obtain ⟨-, -, -, s, hs, hc, -⟩ := hPr
    exact ⟨s, hs, hc⟩
  set π' := π.twAbs ((t : ℂ) * Complex.I) with hπ'
  have hU' : π'.Unitary := by
    rw [hπ', AutomorphicRepresentationsGL.Cusp.twAbs_eq]; exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary π _ (unitaryHecke_abs_imaginary t) hU
  have hsph' : ∀ w ∉ Sg, (π'.loc w).Sph := fun w hw =>
    (RegularReciprocity.RegularAlgebraicPatching.twAbsL k N π w _ hN (hsph w hw)).1
  obtain ⟨ψ, hψ, hψ0', hfix⟩ := RamanujanSelberg.upV k N π'
  have hCb : RamanujanSelberg.Cb ψ := RamanujanSelberg.bdd k N π' hN hU' ψ hψ hψ0'
  have hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g) := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k N e ψ hE hCb
  refine ⟨e, ψ, hC, hE, hψ, fun w hw => ?_, fun τ l hl => ?_⟩
  · have h1 := sat_vec π' e hE ψ hψ hfix w (hsph' w hw)
    have h2 : RamanujanSelberg.satR π' w = (RamanujanSelberg.satR π w).map fun z => ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I)) * z :=
      (RegularReciprocity.RegularAlgebraicPatching.twAbsL k N π w _ hN (hsph w hw)).2
    rwa [h2] at h1
  · have h1 := inf_vec π' e hE ψ hψ τ
    rw [hπ', DeterminantTwist.inf_z, ← inf_eq F hN hF π e μ D hE hPr ψ0 hψ0 hne τ l hl] at h1
    exact h1
end ArtinGaloisProofs.FixedVectorLift
