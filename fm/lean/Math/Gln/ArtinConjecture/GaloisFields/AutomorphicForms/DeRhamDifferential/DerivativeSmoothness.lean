import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.FiniteInfiniteCommute
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix Matrix.Norms.Operator
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem twistedCoord_eq_conj_conjEmbedding (ι : D.K →+* ℂ) (hc : Phi D j (cj D ι)) (h : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι h = inverseTransposeHom₄ (cG D (twistedInfiniteCoordinate D j (cj D ι) h)) := by
  have hn : ¬ Phi D j ι := fun hp => (phi_xor D j ι).mp hp hc
  rw [twistedCoord_eq_ite_embeddingCoord, twistedCoord_eq_ite_embeddingCoord, if_neg hn, if_pos hc]
  congr 1
  ext a b
  have e1 : ((rg D ι h : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b =
      ext D ι ((h.val a b).1 (InfinitePlace.mk ι)) := rfl
  have e2 : ((cG D (rg D (cj D ι) h) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b =
      starRingEnd ℂ (ext D (cj D ι) ((h.val a b).1 (InfinitePlace.mk (cj D ι)))) := rfl
  rw [e1, e2, ext_eq, ext_eq]
  have hm : InfinitePlace.mk (cj D ι) = InfinitePlace.mk ι := InfinitePlace.mk_conjugate_eq ι
  rw [hm]
  have hne := conjEmbedding_ne_self D ι
  by_cases h0 : (InfinitePlace.mk ι).embedding = ι
  · rw [if_pos h0, if_neg (by rw [h0]; exact hne.symm)]; simp
  · have h1 : cj D (InfinitePlace.mk ι).embedding = ι := by
      rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk ι)) with h | h
      · exact absurd h h0
      · exact h
    have h2 : (InfinitePlace.mk ι).embedding = cj D ι := by
      have := congrArg (cj D) h1; rwa [conjEmbedding_conj_self] at this
    rw [if_neg h0, if_pos h2]

theorem eq_of_twistedCoord_eq_on_cmType {h h' : RamanujanSelberg.G D.K D.N} (a : FinOne D h) (b : FinOne D h')
    (e : ∀ ι, Phi D j ι → twistedInfiniteCoordinate D j ι h = twistedInfiniteCoordinate D j ι h') : h = h' := by
  refine eq_of_twistedCoord_eq D j a b fun ι => ?_
  by_cases hp : Phi D j ι
  · exact e ι hp
  · have hc : Phi D j (cj D ι) := by have := phi_xor D j (cj D ι); rw [conjEmbedding_conj_self] at this; tauto
    rw [twistedCoord_eq_conj_conjEmbedding D j ι hc, twistedCoord_eq_conj_conjEmbedding D j ι hc, e _ hc]

abbrev sm : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

abbrev EmbeddingMatrixFamily : Type := EmbeddingsInPhi D j → Matrix (Fin D.N) (Fin D.N) ℂ

def sg : RealLieAlgebraCoordinates D j →L[ℝ] EmbeddingMatrixFamily D j := LinearMap.toContinuousLinearMap
  { toFun := fun Y ι => Matrix.of (Y ι), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def matrixFamilyToRealCoordinates : EmbeddingMatrixFamily D j →L[ℝ] RealLieAlgebraCoordinates D j := LinearMap.toContinuousLinearMap
  { toFun := fun M ι a b => M ι a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem sg_sgi_eq_self (M : EmbeddingMatrixFamily D j) : sg D j (matrixFamilyToRealCoordinates D j M) = M := rfl

def eP (Y : RealLieAlgebraCoordinates D j) : EmbeddingMatrixFamily D j := fun ι => NormedSpace.exp (Matrix.of (Y ι))

theorem lieComponent_eq_of_mem_cmType (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y ι = Matrix.of (Y ⟨ι, h⟩) := by
  unfold rl; rw [dif_pos h]

theorem ex_mul_eq (Y1 Y2 Y3 Y4 : RealLieAlgebraCoordinates D j) (e : eP D j Y1 * eP D j Y2 = eP D j Y3 * eP D j Y4) :
    ex D j Y1 * ex D j Y2 = ex D j Y3 * ex D j Y4 := by
  refine eq_of_twistedCoord_eq_on_cmType D j (finOne_mul D (ex_fin D j _) (ex_fin D j _)) (finOne_mul D (ex_fin D j _) (ex_fin D j _))
    fun ι hι => ?_
  rw [twistedCoord_mul_eq, twistedCoord_mul_eq, twistedCoord_archExp, twistedCoord_archExp, twistedCoord_archExp, twistedCoord_archExp]
  ext1
  simp only [Units.val_mul, expGL_val, lieComponent_eq_of_mem_cmType D j _ ι hι]
  exact congrFun e ⟨ι, hι⟩

theorem expC : ContDiffAt ℝ sm (NormedSpace.exp : EmbeddingMatrixFamily D j → EmbeddingMatrixFamily D j) 0 :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : EmbeddingMatrixFamily D j)).contDiffAt

theorem hasFDerivAt_exp_zero_matrixFamily : HasFDerivAt (NormedSpace.exp : EmbeddingMatrixFamily D j → EmbeddingMatrixFamily D j) (1 : EmbeddingMatrixFamily D j →L[ℝ] EmbeddingMatrixFamily D j) 0 :=
  hasFDerivAt_exp_zero

def lgM : EmbeddingMatrixFamily D j → EmbeddingMatrixFamily D j :=
  (expC D j).localInverse (f' := ContinuousLinearEquiv.refl ℝ (EmbeddingMatrixFamily D j)) (hasFDerivAt_exp_zero_matrixFamily D j) (by simp)

theorem contDiffAt_matrixLog_one : ContDiffAt ℝ sm (lgM D j) 1 := by
  have := (expC D j).to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (EmbeddingMatrixFamily D j)) (hasFDerivAt_exp_zero_matrixFamily D j) (by simp)
  rwa [NormedSpace.exp_zero] at this

theorem eventually_exp_matrixLog : ∀ᶠ M in 𝓝 (1 : EmbeddingMatrixFamily D j), NormedSpace.exp (lgM D j M) = M := by
  have := ((expC D j).hasStrictFDerivAt' (f' := ((ContinuousLinearEquiv.refl ℝ (EmbeddingMatrixFamily D j)) : EmbeddingMatrixFamily D j →L[ℝ] EmbeddingMatrixFamily D j))
    (hasFDerivAt_exp_zero_matrixFamily D j) (by simp)).eventually_right_inverse
  rw [NormedSpace.exp_zero] at this
  exact this

theorem expCoord_eq_exp (Y : RealLieAlgebraCoordinates D j) : eP D j Y = NormedSpace.exp (sg D j Y) :=
  (Pi.exp_def (sg D j Y)).symm

theorem eP_neg_mul_eP (Y : RealLieAlgebraCoordinates D j) : eP D j (-Y) * eP D j Y = 1 := by
  have h := NormedSpace.exp_add_of_commute (𝔸 := EmbeddingMatrixFamily D j) ((Commute.refl (sg D j Y)).neg_left)
  rw [neg_add_cancel, NormedSpace.exp_zero] at h
  rw [expCoord_eq_exp, expCoord_eq_exp, map_neg]; exact h.symm

theorem expCoord_zero : eP D j 0 = 1 := by
  rw [expCoord_eq_exp, map_zero, NormedSpace.exp_zero]

theorem contDiff_eP : ContDiff ℝ sm (eP D j) := by
  apply contDiff_pi.mpr
  intro ι
  have hl : ContDiff ℝ sm (fun Y : RealLieAlgebraCoordinates D j => sg D j Y ι) := ((ContinuousLinearMap.proj ι).comp (sg D j)).contDiff
  exact contDiff_iff_contDiffAt.mpr fun Y =>
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (sg D j Y ι)).contDiffAt).comp Y hl.contDiffAt

def exponentialTripleProduct (Y0 : RealLieAlgebraCoordinates D j) (p : RealLieAlgebraCoordinates D j × RealLieAlgebraCoordinates D j) : EmbeddingMatrixFamily D j := eP D j (-Y0) * eP D j p.1 * eP D j p.2

theorem contDiff_qP (Y0 : RealLieAlgebraCoordinates D j) : ContDiff ℝ sm (exponentialTripleProduct D j Y0) :=
  (contDiff_const.mul ((contDiff_eP D j).comp contDiff_fst)).mul ((contDiff_eP D j).comp contDiff_snd)

theorem qP_self_zero_eq_one (Y0 : RealLieAlgebraCoordinates D j) : exponentialTripleProduct D j Y0 (Y0, 0) = 1 := by
  simp only [exponentialTripleProduct, eP_neg_mul_eP, expCoord_zero, mul_one]

def Phs (Y0 : RealLieAlgebraCoordinates D j) (p : RealLieAlgebraCoordinates D j × RealLieAlgebraCoordinates D j) : RealLieAlgebraCoordinates D j := matrixFamilyToRealCoordinates D j (lgM D j (exponentialTripleProduct D j Y0 p))

theorem Phs_C (Y0 : RealLieAlgebraCoordinates D j) : ContDiffAt ℝ sm (Phs D j Y0) (Y0, 0) := by
  have hl : ContDiffAt ℝ sm (lgM D j) (exponentialTripleProduct D j Y0 (Y0, 0)) := by rw [qP_self_zero_eq_one]; exact contDiffAt_matrixLog_one D j
  exact (matrixFamilyToRealCoordinates D j).contDiff.contDiffAt.comp _ (hl.comp _ (contDiff_qP D j Y0).contDiffAt)

theorem Phs_ev (Y0 : RealLieAlgebraCoordinates D j) : ∀ᶠ p in 𝓝 (Y0, (0 : RealLieAlgebraCoordinates D j)),
    ex D j p.1 * ex D j p.2 = ex D j Y0 * ex D j (Phs D j Y0 p) := by
  have ht : Tendsto (exponentialTripleProduct D j Y0) (𝓝 (Y0, 0)) (𝓝 1) := by
    have := (contDiff_qP D j Y0).continuous.tendsto (Y0, 0); rwa [qP_self_zero_eq_one] at this
  filter_upwards [ht.eventually (eventually_exp_matrixLog D j)] with p hp
  apply ex_mul_eq
  have e1 : eP D j (Phs D j Y0 p) = exponentialTripleProduct D j Y0 p := by rw [expCoord_eq_exp]; exact hp
  rw [e1]
  unfold exponentialTripleProduct
  have h2 : eP D j Y0 * eP D j (-Y0) = 1 := by simpa using eP_neg_mul_eP D j (-Y0)
  rw [← mul_assoc, ← mul_assoc, h2, one_mul]

theorem smooth_dR₂ (F : RamanujanSelberg.G D.K D.N → ℂ) (hF : IsSmoothAtInfinity₂ D j F) (W : RealLieAlgebraCoordinates D j) : IsSmoothAtInfinity₂ D j (fun x => rightDerivative₃ D j F W x) := by
  intro x
  apply contDiff_iff_contDiffAt.mpr
  intro Y0
  have hu : ContDiffAt ℝ sm (Function.uncurry fun Y Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y * ex D j Y'))
      (Y0, (fun _ : RealLieAlgebraCoordinates D j => (0 : RealLieAlgebraCoordinates D j)) Y0) := by
    have hg : ContDiffAt ℝ sm (fun p : RealLieAlgebraCoordinates D j × RealLieAlgebraCoordinates D j => F ((x * ex D j Y0) * ex D j (Phs D j Y0 p))) (Y0, 0) :=
      ((hF (x * ex D j Y0)).contDiffAt).comp _ (Phs_C D j Y0)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Phs_ev D j Y0] with p hp
    show F (x * ex D j p.1 * ex D j p.2) = _
    rw [mul_assoc, hp, ← mul_assoc]
  have h2 := ContDiffAt.fderiv (m := sm) hu contDiffAt_const (by simp)
  exact h2.clm_apply contDiffAt_const

theorem smooth_dC₂ (F : RamanujanSelberg.G D.K D.N → ℂ) (hF : IsSmoothAtInfinity₂ D j F) (Z : ComplexLieAlgebraCoordinates D) : IsSmoothAtInfinity₂ D j (fun x => dC D j F Z x) := by
  intro x
  exact (smooth_dR₂ D j F hF _ x).add (contDiff_const.mul (smooth_dR₂ D j F hF _ x))

end ArtinGaloisProofs.drd
