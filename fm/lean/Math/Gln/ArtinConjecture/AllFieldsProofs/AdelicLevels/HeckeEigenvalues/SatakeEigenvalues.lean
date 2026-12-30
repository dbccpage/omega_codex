import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.InverseEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
open NumberField Finset
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace ArtinAllFieldsProofs.SphericalHeckeFrame
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {σ : Rp (GLv (Fin N) w)} {α : Fin N → ℂ}

theorem rep_L (hα : AutomorphicRepresentationsGL.HeckeM σ α) {j : ℕ} (hj : j ≤ N) {J : Finset (GLv (Fin N) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j))) J) (y : σ.Y)
    (hy : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π x y = y) : ∑ c ∈ J, σ.π c y = UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α j • y := by
  rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.cT]
  exact UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hα hj hJ y hy

theorem rep_fwd (hα : AutomorphicRepresentationsGL.HeckeM σ α) {j : ℕ} (hj : j ≤ N) {J : Finset (GLv (Fin N) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N j) J) (y : σ.Y)
    (hy : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π x y = y) : ∑ c ∈ J, σ.π c y = UnitaryTraceFormula.ev w N j (AutomorphicRepresentationsGL.ms α) • y := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) hj
  rw [← ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.cT_eq_ev_ms hj]
  exact rep_L hα hj (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.reps_conv _ hk1 hk2 (by rw [ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.heckeElement_eq_cocharacter₂]; exact e) hJ) y hy

theorem rep_z (hα : AutomorphicRepresentationsGL.HeckeM σ α) (y : σ.Y) (hy : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π x y = y) :
    σ.π (UnitaryTraceFormula.tk w N N) y = (∏ i, α i) • y := by
  have h := rep_fwd hα le_rfl (ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.reps_central (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (z := UnitaryTraceFormula.tk w N N) ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.z_central) y hy
  rw [Finset.sum_singleton, ← ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.cT_eq_ev_ms le_rfl, ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.lam_eq] at h
  exact h

theorem prod_ne (hα : AutomorphicRepresentationsGL.HeckeM σ α) : (∏ i, α i) ≠ 0 := by
  obtain ⟨y, y0, hy⟩ := hα.1
  intro e
  have h := rep_z hα y hy
  rw [e, zero_smul] at h
  apply y0
  have := congrArg (σ.π (UnitaryTraceFormula.tk w N N)⁻¹) h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this

theorem rep_inv (hα : AutomorphicRepresentationsGL.HeckeM σ α) {i : ℕ} (hi : i ≤ N) {J : Finset (GLv (Fin N) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N i)⁻¹ J) (y : σ.Y)
    (hy : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π x y = y) :
    ∑ c ∈ J, σ.π c y = UnitaryTraceFormula.ev w N i ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)) • y := by
  have hR0 := ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.reps_mul_central (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.z_central hJ
  rw [ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.tk_inv_mul_tk_eq (w := w) hi] at hR0
  have h2 := rep_L hα (Nat.sub_le N i) hR0 y hy
  have inj : Set.InjOn (· * UnitaryTraceFormula.tk w N N) (J : Set (GLv (Fin N) w)) := fun a _ b _ e => mul_right_cancel e
  replace h2 : ∑ c ∈ J, σ.π (c * UnitaryTraceFormula.tk w N N) y = UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α (N - i) • y := by
    rw [← h2]
    convert (Finset.sum_image (f := fun c => σ.π c y) inj).symm
  have h3 : ∑ c ∈ J, σ.π (c * UnitaryTraceFormula.tk w N N) y = (∏ a, α a) • ∑ c ∈ J, σ.π c y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Module.End.mul_apply, rep_z hα y hy, map_smul]
  have p0 := prod_ne hα
  rw [h3, ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.heckeEigenvalue_sub_eq_prod_mul_inv hi α (fun a => (Finset.prod_ne_zero_iff.1 p0) a (Finset.mem_univ a)), mul_smul] at h2
  exact smul_right_injective _ p0 h2

end ArtinAllFieldsProofs.SphericalHeckeFrame
