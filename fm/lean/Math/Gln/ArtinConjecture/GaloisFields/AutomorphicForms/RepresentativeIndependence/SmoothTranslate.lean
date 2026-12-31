import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.LogDeterminantNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.DerivativeSmoothness
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

def mP (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N)
    (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j := fun τ => (twistedInfiniteCoordinate D j τ.1 (ι (g, 1))).val

theorem mP_mul (g h : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : mP j M ι (g * h) = mP j M ι g * mP j M ι h := by
  funext τ
  show (twistedInfiniteCoordinate D j τ.1 (ι (g * h, 1))).val = _ * _
  rw [show ((g * h, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = (g, 1) * (h, 1) from Prod.ext rfl (one_mul 1).symm,
    map_mul, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_mul, Units.val_mul]
  rfl

theorem mP_one : mP j M ι (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) = 1 := by
  have h := mP_mul (j := j) (ι := ι) 1 (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n)
  rw [one_mul] at h
  funext τ
  have hu : IsUnit (mP j M ι 1 τ) := (twistedInfiniteCoordinate D j τ.1 (ι (1, 1))).isUnit
  exact hu.mul_left_cancel (((mul_one _).trans (congrFun h τ)).symm)

set_option maxHeartbeats 800000 in
theorem smooth_auxiliaryMap (hI : IsStandardIdentification j M ι) : UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG (mP j M ι) := by
  obtain ⟨sg, hsg⟩ := hI.inf
  let e : Fin D.N ≃ Fin (M.n + 1) := finCongr M.hN
  intro x
  let F : (AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) → ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j := fun X τ a b =>
    if sg τ.1 then X (plQ τ.1) (e a) (e b) else Complex.conjCLE (X (plQ τ.1) (e a) (e b))
  refine ⟨F, ?_, Filter.Eventually.of_forall fun g => funext fun τ => Matrix.ext fun a b => ?_⟩
  · let Fl : (AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) →ₗ[ℝ] ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j :=
      { toFun := F
        map_add' := fun X Y => by
          funext τ; ext a b
          show _ = F X τ a b + F Y τ a b
          by_cases hb : sg τ.1 <;> simp [F, hb]
        map_smul' := fun r X => by
          funext τ; ext a b
          show _ = r • F X τ a b
          by_cases hb : sg τ.1 <;> simp [F, hb] }
    exact (LinearMap.toContinuousLinearMap Fl).contDiff
  · have h := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val (e a) (e b)) (hsg g τ.1 τ.2)
    have hl : (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j τ.1 (ι (g, 1)))).val (e a) (e b) = mP j M ι g τ a b := by
      simp [ArtinGalois.HarmonicCochainModel.cG, Matrix.reindexAlgEquiv, mP, e]
    rw [← hl, h]
    by_cases hb : sg τ.1 <;> simp [F, hb] <;> rfl

theorem exists_contDiffAt_local_log : ∃ L : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j → ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j,
    (∀ᶠ X in nhds (1 : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L X) ∧
    ∀ᶠ X in nhds (1 : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j), NormedSpace.exp (L X) = X := by
  have hC : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (NormedSpace.exp : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j → ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  let eR := ContinuousLinearEquiv.refl ℝ (ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j)
  refine ⟨hC.localInverse (f' := eR) (ArtinGaloisProofs.drd.hasFDerivAt_exp_zero_matrixFamily D j) (by simp), ?_, ?_⟩
  · have h := hC.to_localInverse (f' := eR) (ArtinGaloisProofs.drd.hasFDerivAt_exp_zero_matrixFamily D j) (by simp)
    rw [NormedSpace.exp_zero] at h
    exact (h.eventually (by simp)).mono fun X hX => hX.of_le le_top
  · have h := (hC.hasStrictFDerivAt' (f' := ((eR : ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j →L[ℝ] ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j)))
      (ArtinGaloisProofs.drd.hasFDerivAt_exp_zero_matrixFamily D j) (by simp)).eventually_right_inverse
    rw [NormedSpace.exp_zero] at h
    exact h

theorem smooth_comp_translate_iota (hI : IsStandardIdentification j M ι) {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (h0 : RamanujanSelberg.G D.K D.N) :
    UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG (fun g => F (h0 * ι (g, 1))) := by
  obtain ⟨L, hLC, hLR⟩ := exists_contDiffAt_local_log (D := D) (j := j)
  refine UnitaryBaseChange.IsLocallySmoothRestriction.of_ev fun x => ?_
  obtain ⟨P, hP, hPe⟩ := smooth_auxiliaryMap hI x
  let Q : (AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) → ArtinGaloisProofs.drd.EmbeddingMatrixFamily D j := fun X => mP j M ι x⁻¹ * P X
  have hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q := contDiff_const.mul hP
  have hQx : Q ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r x) = 1 := by
    show mP j M ι x⁻¹ * P _ = 1
    rw [← hPe.self_of_nhds, ← mP_mul, inv_mul_cancel, mP_one]
  have ht : Tendsto Q (nhds ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r x)) (nhds 1) := hQx ▸ hQ.continuous.tendsto _
  refine ⟨fun X => F (h0 * ι (x, 1) * ex D j (ArtinGaloisProofs.drd.matrixFamilyToRealCoordinates D j (L (Q X)))), ?_, ?_⟩
  · filter_upwards [ht.eventually hLC] with X hX
    have hX' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L (Q X) := hX
    exact (hF (h0 * ι (x, 1))).contDiffAt.comp X ((ArtinGaloisProofs.drd.matrixFamilyToRealCoordinates D j).contDiff.contDiffAt.comp X (hX'.comp X hQ.contDiffAt))
  · have hr : ∀ᶠ g in nhds x, NormedSpace.exp (L (Q ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r g))) = Q ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r g) :=
      ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.emb.continuous.continuousAt.eventually (ht.eventually hLR))
    filter_upwards [hPe, hr] with g hg hge
    show F _ = F _
    have key : ι (x⁻¹ * g, 1) = ex D j (ArtinGaloisProofs.drd.matrixFamilyToRealCoordinates D j (L (Q ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r g)))) := by
      refine ArtinGaloisProofs.drd.eq_of_twistedCoord_eq_on_cmType D j ?_ (ArtinGaloisProofs.drd.ex_fin D j _) fun τ hτ => ?_
      · refine (ArtinGaloisProofs.drd.finOne_iff D _).2 fun a b => ?_
        have h := congrArg (fun u : FiniteAdelicGL₁₁ D => u.val a b) (hI.fin1 (x⁻¹ * g))
        simp only [Units.val_one, Matrix.one_apply] at h
        exact h
      · rw [ArtinGaloisProofs.drd.twistedCoord_archExp]
        ext1
        rw [ArtinGaloisProofs.drd.expGL_val, ArtinGaloisProofs.drd.lieComponent_eq_of_mem_cmType D j _ τ hτ]
        have h := congrFun (ArtinGaloisProofs.drd.expCoord_eq_exp D j (ArtinGaloisProofs.drd.matrixFamilyToRealCoordinates D j (L (Q ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r g))))) ⟨τ, hτ⟩
        rw [ArtinGaloisProofs.drd.sg_sgi_eq_self, hge] at h
        refine Eq.trans ?_ h.symm
        show mP j M ι (x⁻¹ * g) ⟨τ, hτ⟩ = (mP j M ι x⁻¹ * P _) ⟨τ, hτ⟩
        rw [mP_mul, hg]
    rw [← key, mul_assoc, ← map_mul]
    congr 3
    exact Prod.ext (mul_inv_cancel_left x g).symm (one_mul 1).symm

end ArtinGaloisProofs.WedgeCentralDirection
