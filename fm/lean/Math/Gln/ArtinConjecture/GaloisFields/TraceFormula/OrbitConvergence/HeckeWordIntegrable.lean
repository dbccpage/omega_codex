import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.ThetaIntegrable
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N : ℕ} {Φ : RamanujanSelberg.G k N → ℂ}

theorem word_int (H : Hyp g N Φ) (t : RamanujanSelberg.G k N) (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k)))
    (g0 : RamanujanSelberg.G k N) :
    IntegrableOn (fun u : AdelicUpperUnipotent k N => l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f)
      (fun x => g.θ Φ (u.1 * 1 * x * t⁻¹)) g0 * ((g.Z N).χ u.1)⁻¹) (g.Z N).DU (g.Z N).μU := by
  induction l generalizing g0 with
  | nil =>
    have e : (fun u : AdelicUpperUnipotent k N => ([] : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))).foldr
        (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => g.θ Φ (u.1 * 1 * x * t⁻¹)) g0 * ((g.Z N).χ u.1)⁻¹) =
        fun u : AdelicUpperUnipotent k N => (∑' s : g.RationalSymmetricSpaceModCenter N, Φ (g.act s.out.1.1 (u.1 * (g0 * t⁻¹)))) * ((g.Z N).χ u.1)⁻¹ := by
      funext u; simp only [List.foldr_nil, GlobalChoices.θ, mul_one, mul_assoc]
    rw [e]
    exact th_int H (g0 * t⁻¹)
  | cons p l ih =>
    have e : (fun u : AdelicUpperUnipotent k N => (p :: l).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f)
        (fun x => g.θ Φ (u.1 * 1 * x * t⁻¹)) g0 * ((g.Z N).χ u.1)⁻¹) =
        fun u : AdelicUpperUnipotent k N => ∑ h ∈ (ArtinGaloisProofs.SpectralMeasureMeasurability.orbit_finite p.1 p.2).toFinset,
          l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => g.θ Φ (u.1 * 1 * x * t⁻¹))
            (g0 * RamanujanSelberg.finitePlaceEmbedding p.1 h.out) * ((g.Z N).χ u.1)⁻¹ := by
      funext u; rw [List.foldr_cons, ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq, Finset.sum_mul]
    rw [e]
    exact integrable_finsetSum _ fun h _ => ih _

theorem orbitSum_converges (H : Hyp g N Φ) : ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.OrbitSumAbsolutelyConverges g Φ := by
  haveI := ArtinGaloisProofs.SpectralMeasureMeasurability.bsU (k := k) (r := N)
  refine ⟨fun u _ => summable_norm_orbit H u.1, ?_, fun A => ?_⟩
  · have := integrableOn_tsum_norm_act_unipotent H 1
    simp only [mul_one] at this
    exact this
  · have := (continuous_partial_tsum_act_unipotent H 1 A).mul (chi_inv_cont (g := g) (N := N))
    simp only [mul_one] at this
    exact this.aestronglyMeasurable

end ArtinGaloisProofs.OrbitalConvergence
