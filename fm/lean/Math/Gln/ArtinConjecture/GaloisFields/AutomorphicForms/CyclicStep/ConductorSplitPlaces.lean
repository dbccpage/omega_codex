import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.ConductorStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFamilies
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.Determination
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepCond2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open ArtinGalois.StepConductorPieces (pv)

theorem isInd_of_isRes {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) {n : ℕ} (V : WD x n) (U : WD y n)
    (h : WD.IsRes e V U) : WD.IsInd (ι := Unit) (fun _ => e) (fun _ => U) V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨by simp [hd], fun _ => ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), ?_, fun _ => ⟨?_, fun w' w hw => ?_⟩⟩
  · apply eq_top_iff.2
    refine le_trans ?_ (le_iSup _ ())
    refine le_trans ?_ (le_iSup _ (1 : x.W))
    rw [map_one, one_mul]
    intro v _
    refine ⟨(X : Matrix (Fin n) (Fin n) ℂ).mulVec v, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · calc V.N * ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ((X : Matrix (Fin n) (Fin n) ℂ) * V.N) *
          ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          simp [← mul_assoc]
      _ = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (U.N * (X : Matrix (Fin n) (Fin n) ℂ)) *
          ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by rw [hN]
      _ = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * U.N := by simp [mul_assoc]
  · have h2 := hρ w' w hw
    calc V.ρ w * ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ((X : Matrix (Fin n) (Fin n) ℂ) * V.ρ w) *
          ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          simp [← mul_assoc]
      _ = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (U.ρ w' * (X : Matrix (Fin n) (Fin n) ℂ)) *
          ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by rw [h2]
      _ = ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * U.ρ w' := by simp [mul_assoc]

theorem res_cast {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n m : ℕ} (h : n = m) (V : WD x n) (U : WD y m) :
    WD.IsRes e (h ▸ V : WD x m) U → WD.IsRes e V (h.symm ▸ U : WD y n) := by
  subst h; exact id

theorem tr_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by
  subst h; rfl

theorem splitB : SplitB := by
  intro hM hI a ε r hL F K _ _ _ _ _ hTC hGal hP n w he hf
  obtain ⟨e, heO⟩ := (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc F K w).1
  have hdeg : e.deg = 1 := by rw [(ArtinGaloisProofs.e_deg.deg_eq w e heO).1, he, hf]
  obtain ⟨cI, hcI⟩ := hI a ε r hL F K w e heO n n
  refine ⟨cI, fun A A' φ X hA hA' hAE hφ hX hn => ?_⟩
  subst hn
  obtain ⟨θ, hθ⟩ := ((ArtinGalois.EN.nOpsEx_holds hM.llc a ε r hL F K).1 φ φ).2.2.2.2
  have htr := (hM.split a ε r hL F K hTC hGal hP A A' φ θ X hA hA' hAE hφ hθ hX).2 w he hf
  obtain ⟨hθn, hres, -⟩ := hθ
  have hsX : SmallF (X.fin w) := (hM.small a ε r hL K A' X hA' hX).1 w
  have hsφ : SmallF (φ.fin (pv (F := F) w)) := (hM.small a ε r hL F A φ hA hφ).1 _
  have hR := hres w e heO
  have hsθ : SmallF (θ.fin w) := ArtinGaloisProofs.SmallnessUnderOperations.small_res e hR (ArtinGaloisProofs.SmallnessUnderOperations.small_cast hθn hsφ)
  have hXθ : X.n = θ.n := by
    have h1 := congrFun htr 1
    simp only [LocalCorrespondence.WD.tr, map_one, Matrix.trace_one, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hiso := ArtinGalois.E.smallIsoOfTraceEq_holds _ _ (hXθ ▸ X.fin w : WD (lf w) θ.n) (θ.fin w) (ArtinGaloisProofs.SmallnessUnderOperations.small_cast hXθ hsX) hsθ
    (by rw [tr_cast]; exact htr)
  have h1 : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (θ.fin w) := by
    rw [← conductorExponent_cast₂ ε hXθ, ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso hiso]
  have hInd := isInd_of_isRes e hdeg _ _ (res_cast e hθn _ _ hR)
  have h2 := (nab _ _).1 (hcI _ _ hInd)
  rw [conductorExponent_cast₂, hf] at h2
  rw [nab, h1, abs_sub_comm]
  simpa using h2

end ArtinGaloisProofs.stepCond2
