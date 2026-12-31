import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.GenericComponent
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount ArtinGalois.AutomorphicHeckeAnalysis.MemK2

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem weilDeligne_tempered_of_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (hU : U.IsTemperedParameter) : V.IsTemperedParameter := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨k, d, W, hE, hn, j, hsup, hj⟩ := hU
  have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B → X⁻¹.val * A = B * X⁻¹.val := by
    intro A B e
    calc X⁻¹.val * A = X⁻¹.val * (A * X.val) * X⁻¹.val := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = B * X⁻¹.val := by rw [e, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨k, d, W, hE, hn, fun i => X⁻¹.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have hsurj : LinearMap.range (X⁻¹.val).mulVecLin = ⊤ := by
      refine LinearMap.range_eq_top.2 fun y => ⟨Matrix.mulVec X.val y, ?_⟩
      simp [Matrix.mulVec_mulVec]
    simp_rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, hsup, Submodule.map_top, hsurj]
  · show V.N * (X⁻¹.val * j i) = X⁻¹.val * j i * (W i).N
    rw [← Matrix.mul_assoc, ← conj _ _ hN, Matrix.mul_assoc, (hj i).1, ← Matrix.mul_assoc]
  · show V.ρ w * (X⁻¹.val * j i) = _ • (X⁻¹.val * j i * (W i).ρ w)
    rw [← Matrix.mul_assoc, ← conj _ _ (hρ w), Matrix.mul_assoc, (hj i).2 w, Matrix.mul_smul, ← Matrix.mul_assoc]

theorem weilDeligne_tempered_of_cast {m : ℕ} (h : n = m) (V : LocalCorrespondence.WD x n) (hV : (h ▸ V : LocalCorrespondence.WD x m).IsTemperedParameter) : V.IsTemperedParameter := by
  subst h; exact hV

theorem wd_iso_refl (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩
end wd

theorem towerComponentsTempered_holds : TowerComponentsTempered := by
  intro pre k _ _ hk Tw n e t φ hφ hN hm w hw σ hl a ε r hL
  obtain ⟨hIn, tr, hMS, hNP, hOne, hsl, hE1, hEP, sphericalCuspFormTranslate_holds, hSCF⟩ := pre
  have hs := member_sph hm
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL hs
  obtain ⟨w', hw'⟩ := Tw.ne
  obtain ⟨σ', hl'⟩ := comp_ex tr _ hs w'
  have hsc : ArtinGalois.Aut.IsSupercuspidalAt w' φ := ⟨σ', hl', sc_sd sphericalCuspFormTranslate_holds hsl hE1 hm hw' hl'⟩
  obtain ⟨htemp, -⟩ := tr.caraianiRamanujanSupercuspidalCase a ε r hL k ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ Φ hm.1.2.2 ⟨n, rfl⟩ ⟨w', hsc⟩ hΦ
  obtain ⟨hn, hpar⟩ := (tr.compF a ε r hL k _ hs).2.2 Φ hΦ
  have hp : ArtinGalois.Aut.HasFiniteLocalParameter r w φ (r (LocalCorrespondence.lf w) (2 * n + 1) σ) := ⟨σ, hl, wd_iso_refl _⟩
  exact weilDeligne_tempered_of_cast hn _ (weilDeligne_tempered_of_iso ((hpar w _).1 hp) (htemp w))

end ArtinGaloisProofs.TowerMemberLocalComponents
