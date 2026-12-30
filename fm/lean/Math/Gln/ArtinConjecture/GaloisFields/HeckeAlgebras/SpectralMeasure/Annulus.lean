import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.SatakeAnnulusBound
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section ann
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r)

theorem bd_ae [Z.μ.IsMulRightInvariant] [NeZero r] {Sg : Finset (RamanujanSelberg.Pl k)} {w : RamanujanSelberg.G k r → ℂ}
    {ν : Measure (Dat k)} (hw : Z.L2 Sg w) (hν : Z.IsSphericalSpectralMeasure Sg w ν) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (i : ℕ) (hi : i ≤ r) :
    ∀ᵐ x ∂ν, ‖evX x v (gi v r i)‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) (r - i)‖ ∧
      ‖evX x v (gi v r i)⁻¹‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) i‖ := by
  obtain ⟨J1, hJ1⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) (gi v r i)⁻¹
  obtain ⟨J2, hJ2⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) (gi v r i)
  have c1 := card_lam v _ hJ1
  have c2 := card_lam v _ hJ2
  rw [heckeEigenvalue_generator_inv v (t0_ne v) hi, prod_t0, inv_one, one_mul] at c1
  rw [heckeEigenvalue_minuscule₂ v (t0_ne v) hi] at c2
  have hJ1' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (gi v r i)⁻¹ J1 := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ1
  have hJ2' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (gi v r i) J2 := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ2
  filter_upwards [ev_bound Z hw hν hv _ hJ1', ev_bound Z hw hν hv _ hJ2'] with x h1 h2
  rw [inv_inv] at h1
  refine ⟨h1.trans (le_of_eq ?_), h2.trans (le_of_eq ?_)⟩
  · rw [← c1, Complex.norm_natCast]
  · rw [← c2, Complex.norm_natCast]

end ann

theorem spectralMeasureOnAnnulus_of (hR : AdelicHaarRightInvariant) : SpectralMeasureOnAnnulus := by
  intro hG k _ _ _ r Z hr Sg w ν hw hν
  haveI := hR k r Z hr
  haveI : NeZero r := ⟨hr.ne'⟩
  have hall : ∀ᵐ x ∂ν, ∀ v : RamanujanSelberg.Pl k, v ∉ Sg → ∀ i : Fin (r + 1),
      ‖evX x v (gi v r i)‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) (r - i)‖ ∧
        ‖evX x v (gi v r i)⁻¹‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) i‖ := by
    rw [ae_all_iff]; intro v
    by_cases hv : v ∈ Sg
    · exact ae_of_all _ fun x h => absurd hv h
    · filter_upwards [ae_all_iff.2 fun i : Fin (r + 1) => bd_ae Z hw hν hv i (Nat.lt_succ_iff.1 i.2)] with x hx
      exact fun _ i => hx i
  filter_upwards [hall, hν.2.1] with x hx hc v hv
  obtain ⟨t, ht, hxt⟩ := hc.2 v hv
  refine ⟨t, fun j => ann_of_bounds v hr ht (fun i hi => ?_) (fun i hi => ?_) j, hxt⟩
  · have := (hx v hv ⟨i, Nat.lt_succ_of_le hi⟩).1
    rwa [evalDatum_eq_heckeEigenvalue ht hxt, heckeEigenvalue_minuscule₂ v ht hi] at this
  · have := (hx v hv ⟨i, Nat.lt_succ_of_le hi⟩).2
    rwa [evalDatum_eq_heckeEigenvalue ht hxt, heckeEigenvalue_generator_inv v ht hi] at this

end ArtinGaloisProofs.HeckeSpectralMeasurePair
