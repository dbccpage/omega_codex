import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralHeckeAction.Eigenfunctions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocallyConstantFibres
import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightsAndCountability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
set_option autoImplicit false
open NumberField MeasureTheory Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem cnt_quot (v : RamanujanSelberg.Pl k) : Countable (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := by
  haveI := ArtinGaloisProofs.SpectralMeasureRelations.scG v r
  exact ArtinGaloisProofs.t6_ht.cnt_open _ (ArtinGaloisProofs.HeckeLevelConjugation.isOpen_integralGL_adicCompletion v r)

theorem hecke_quotient_out (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (φ : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v (Quotient.out (y : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)) φ = RamanujanSelberg.hecke v y φ := by
  funext g
  unfold RamanujanSelberg.hecke
  rw [QuotientGroup.out_eq']

theorem evX_quotient_out_inv (x : Dat k) (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) :
    evX x v (Quotient.out (y : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r))⁻¹ = evX x v y⁻¹ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) y
  rw [hh, mul_inv_rev]
  exact evX_mul_left_of_mem_integral x v y⁻¹ (inv_mem h.2)

end ArtinGaloisProofs.FamilyHeckeAction

open NumberField MeasureTheory Filter ArtinGaloisProofs.FamilyHeckeAction ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair in
theorem ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily.fibreHeckeEigenvalues_holds : ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily.FibreHeckeEigenvalues := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily.FibreHeckeEigenvalues
  intro hSpec hSat hSp2 hKer hAppr hUni k _ _ _ r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hrep E hEm hE1 hE2 hE3
  haveI := hrep.1
  haveI : ∀ v : RamanujanSelberg.Pl k, Countable (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := fun v => cnt_quot v
  have hmain : ∀ᵐ p ∂ν, ∀ z : (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r), ∀ N : ℕ,
      z.1 ∉ Sg → ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke z.1 (Quotient.out z.2) (E p) g =
        TruncatedHeckeEigenvalue z.1 (Quotient.out z.2) (RamanujanSelberg.q z.1 ^ (r : ℝ) + N) p.1 * E p g := by
    rw [ae_all_iff]; intro z
    rw [ae_all_iff]; intro N
    by_cases hv : z.1 ∈ Sg
    · exact Eventually.of_forall fun p h => absurd hv h
    · filter_upwards [hecke_ae_eq_truncatedHeckeEigenvalue_mul hSp2 hUni Z hr hC hW hev hrep hEm hE2 hE3 hv (Quotient.out z.2)
        (R := RamanujanSelberg.q z.1 ^ (r : ℝ) + N) (le_add_of_nonneg_right (Nat.cast_nonneg N))] with p hp _
      exact hp
  filter_upwards [hmain, hE1] with p hp hW1 v hv y
  obtain ⟨t, ht, hx⟩ := hW1.2.1 v hv
  obtain ⟨N, hN⟩ := exists_forall_ge_mem_annulusData ht hx
  have hq : 0 ≤ RamanujanSelberg.q v ^ (r : ℝ) := Real.rpow_nonneg (one_pos.trans (q_gt v)).le _
  have hmem := hN (RamanujanSelberg.q v ^ (r : ℝ) + N) (le_add_of_nonneg_left hq)
  filter_upwards [hp ⟨v, (y : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)⟩ N hv] with g hg
  rw [hecke_quotient_out, truncatedHeckeEigenvalue_of_mem _ hmem, evX_quotient_out_inv] at hg
  exact hg
