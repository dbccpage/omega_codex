import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityExponents
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.WeilDeligneSumIsoInvariance
open LocalCorrespondence (lf WD)

theorem isSum_iso {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ}
    {U U' : WD x n} (h : WD.IsSum V s U) (hi : U.Iso U') : WD.IsSum V s U' := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  obtain ⟨X, hN, hρ⟩ := hi
  refine ⟨hn, fun i => (X : Matrix (Fin n) (Fin n) ℂ) * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have e : ∀ i, LinearMap.range (((X : Matrix (Fin n) (Fin n) ℂ) * j i).mulVecLin) =
        (LinearMap.range (j i).mulVecLin).map (X : Matrix (Fin n) (Fin n) ℂ).mulVecLin := by
      intro i; rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [e, ← Submodule.map_iSup, hsp, Submodule.map_top]
    refine LinearMap.range_eq_top.2 fun y => ⟨Matrix.mulVec (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ) y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · show U'.N * ((X : Matrix (Fin n) (Fin n) ℂ) * j i) = (X : Matrix (Fin n) (Fin n) ℂ) * j i * (V i).N
    rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
  · show U'.ρ w * ((X : Matrix (Fin n) (Fin n) ℂ) * j i) =
      LocalCorrespondence.LF.nrm (s i) w • ((X : Matrix (Fin n) (Fin n) ℂ) * j i * (V i).ρ w)
    rw [← Matrix.mul_assoc, hρ w, Matrix.mul_assoc, (hj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

end ArtinGaloisProofs.WeilDeligneSumIsoInvariance

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem ArtinGalois.AutomorphicHeckeAnalysis.ParameterExponentBound.expPt_holds : ArtinGalois.AutomorphicHeckeAnalysis.ParameterExponentBound.ExpPt := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ParameterExponentBound.ExpPt
  intro hT _hNP k _ _ k' L K _ _ hS T r c t S hPt a ε rr hL w σ hSP a' ε' rr' hL'
  have hsph : ∀ i, Sph (S.f i).φ := hPt.1.2
  obtain ⟨φ, hφ⟩ := (hT.comp a ε rr hL k S hsph).1
  have hsm : Small φ := hT.small a ε rr hL k S φ hPt.1 hφ
  obtain ⟨-, hD⟩ := ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε rr hL k S φ hsph hφ w
  obtain ⟨h, hiso⟩ := hD r _ hSP
  obtain ⟨kk, d, V, tt, hV, hs1, -⟩ := hsm.1 w
  have e1 : (rr (LocalCorrespondence.lf w) r σ).Iso (rr' (LocalCorrespondence.lf w) r σ) :=
    hT.llc.2.2.2.2.2.1 a ε rr a' ε' rr' hL hL' _ r σ
  refine ⟨kk, d, V, fun i => (tt i : ℂ), fun i => (hV i).1, fun i => by simpa using (hV i).2, ?_⟩
  subst h
  exact ArtinGaloisProofs.WeilDeligneSumIsoInvariance.isSum_iso (ArtinGaloisProofs.WeilDeligneSumIsoInvariance.isSum_iso hs1 hiso) e1
