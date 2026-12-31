import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.SatakeAnnulusBound
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeDataUniqueness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

section bounds
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem exists_norm_le_of_mem_sp {φ ψ : RamanujanSelberg.G F n → ℂ} (h : ψ ∈ SatakeSpan φ) : ∃ C, ∀ g, ‖ψ g‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem y hy => exact hy.2.1.bdd
  | zero => exact ⟨0, fun g => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨C1, h1⟩ := ha
    obtain ⟨C2, h2⟩ := hb
    exact ⟨C1 + C2, fun g => (norm_add_le _ _).trans (add_le_add (h1 g) (h2 g))⟩
  | smul z a _ ha =>
    obtain ⟨C, hC⟩ := ha
    exact ⟨‖z‖ * C, fun g => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩

theorem eig_le {ψ : RamanujanSelberg.G F n → ℂ} {C : ℝ} (hC : ∀ g, ‖ψ g‖ ≤ C) (h0 : ψ ≠ 0) {lam : ℂ} {N : ℝ}
    (hb : ∀ x, ‖lam‖ * ‖ψ x‖ ≤ N * (⨆ g, ‖ψ g‖)) : ‖lam‖ ≤ N := by
  have hB : BddAbove (Set.range fun g => ‖ψ g‖) := ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩
  obtain ⟨g0, hg0⟩ : ∃ g, ψ g ≠ 0 := by
    by_contra hh; push Not at hh; exact h0 (funext hh)
  have hS : 0 < ⨆ g, ‖ψ g‖ := (norm_pos_iff.2 hg0).trans_le (le_ciSup hB g0)
  have : ‖lam‖ * (⨆ g, ‖ψ g‖) ≤ N * (⨆ g, ‖ψ g‖) := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    exact ciSup_le hb
  exact le_of_mul_le_mul_right this hS

theorem hecke_le₂ {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F n → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g)
    (hB : BddAbove (Set.range fun g => ‖ψ g‖)) {g : GL (Fin n) (v.adicCompletion F)}
    {J : Finset (GL (Fin n) (v.adicCompletion F))} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J) (x : RamanujanSelberg.G F n) :
    ‖RamanujanSelberg.hecke v g ψ x‖ ≤ J.card * ⨆ y, ‖ψ y‖ := by
  rw [ArtinGaloisProofs.a12_satake.hecke_J hK (one_mem _) (one_mem _) (by group : g = 1 * g * 1)
    (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ) x]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun h _ => le_ciSup hB _

theorem sat_nz [NeZero n] {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F n → ℂ} (h0 : ψ ≠ 0) {t : Fin n → ℂ}
    (hS : RamanujanSelberg.Sat v ψ (Finset.univ.val.map t)) (i : Fin n) : t i ≠ 0 := by
  have hK := hS.2.1
  have e := hS.2.2 (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl
  obtain ⟨k1, k2, J, h1, h2, ed, -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl
  have hz := ArtinGaloisProofs.HeckeSpectralMeasurePair.reps_z (k := F) (r := n) v
  have key : ∀ x, ψ (x * RamanujanSelberg.finitePlaceEmbedding v (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi v n n)) = (Finset.univ.val.map t).esymm n * ψ x := by
    intro x
    have := e x
    rw [ArtinGaloisProofs.a12_satake.hecke_J hK h1 h2 ed (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hz) x, Finset.sum_singleton] at this
    rw [this]; simp
  intro hti
  have hp : (Finset.univ.val.map t).esymm n = 0 := by
    rw [Finset.esymm_map_val,
      show Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} by
        simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n)), Finset.sum_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hti
  apply h0; funext y
  have := key (y * (RamanujanSelberg.finitePlaceEmbedding v (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi v n n))⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one, hp, zero_mul] at this
  exact this

theorem cc_t0_symm (v : RamanujanSelberg.Pl F) {i : ℕ} (hi : i ≤ n) :
    ArtinGaloisProofs.a12_satake.cc v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 v n) (n - i) = ArtinGaloisProofs.a12_satake.cc v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 v n) i := by
  rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.cc_eq, ArtinGaloisProofs.HeckeSpectralMeasurePair.cc_eq, ArtinGaloisProofs.HeckeSpectralMeasurePair.δ_symm v hi]
  congr 1
  rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.esymm_compl (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0_ne v) hi, ArtinGaloisProofs.HeckeSpectralMeasurePair.prod_t0, one_mul,
    ArtinGaloisProofs.HeckeSpectralMeasurePair.esymm_t0_inv]

theorem sat_ann {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F n → ℂ} (hb : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (h0 : ψ ≠ 0) (hn : 1 ≤ n)
    {t : Fin n → ℂ} (hS : RamanujanSelberg.Sat v ψ (Finset.univ.val.map t)) (j : Fin n) :
    RamanujanSelberg.q v ^ (-(n : ℝ)) ≤ ‖t j‖ ∧ ‖t j‖ ≤ RamanujanSelberg.q v ^ (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have ht : ∀ i, t i ≠ 0 := sat_nz h0 hS
  obtain ⟨C, hC⟩ := hb
  have hB : BddAbove (Set.range fun g => ‖ψ g‖) := ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩
  have lam_le : ∀ g (J : Finset (GL (Fin n) (v.adicCompletion F))), DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J →
      ‖sphericalHeckeEigenvalue₂ v t g‖ ≤ J.card := by
    intro g J hJ
    refine eig_le hC h0 (fun x => ?_)
    rw [← norm_mul, ← ArtinGaloisProofs.a12_satake.clause1 v ψ t g x hS ht]
    exact hecke_le₂ hS.2.1 hB hJ x
  have c0 : ∀ i ≤ n, ‖ArtinGaloisProofs.a12_satake.cc v t i‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 v n) i‖ := by
    intro i hi
    obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := F) (n := n) (v := v) (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi v n i)
    have h := lam_le _ J hJ
    have c := ArtinGaloisProofs.HeckeSpectralMeasurePair.card_lam v _ hJ
    rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_minuscule₂ v ht hi] at h
    rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_minuscule₂ v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0_ne v) hi] at c
    rw [← c, Complex.norm_natCast]; exact h
  have c1 : ∀ i ≤ n, ‖(∏ j, t j)⁻¹ * ArtinGaloisProofs.a12_satake.cc v t (n - i)‖ ≤
      ‖ArtinGaloisProofs.a12_satake.cc v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 v n) (n - i)‖ := by
    intro i hi
    obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := F) (n := n) (v := v) (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi v n i)⁻¹
    have h := lam_le _ J hJ
    have c := ArtinGaloisProofs.HeckeSpectralMeasurePair.card_lam v _ hJ
    rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_generator_inv v ht hi] at h
    rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_generator_inv v (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0_ne v) hi, ArtinGaloisProofs.HeckeSpectralMeasurePair.prod_t0, inv_one, one_mul] at c
    rw [← c, Complex.norm_natCast]; exact h
  refine ArtinGaloisProofs.HeckeSpectralMeasurePair.ann_of_bounds v hn ht (fun i hi => ?_) (fun i hi => ?_) j
  · rw [cc_t0_symm v hi]; exact c0 i hi
  · rw [← cc_t0_symm v hi]; exact c1 i hi

end bounds
end ArtinGaloisProofs.SatakeDataUniqueness
