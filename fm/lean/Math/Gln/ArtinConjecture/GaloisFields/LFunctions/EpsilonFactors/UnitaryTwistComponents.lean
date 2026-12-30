import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalComponents

section loc
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem localComponent_unitaryTwist (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (t : ℝ) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (hσ : ArtinGalois.Aut.Loc w f.φ σ) :
    ArtinGalois.Aut.Loc w (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)).φ (ArtinGaloisProofs.F8B_tw.twIrr σ
      (ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w)
      (ArtinGaloisProofs.CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w f.n)) := by
  have hτ := ArtinGaloisProofs.CuspFormCharacterTwist.tw_loc (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) f.cusp hσ
  refine ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.loc_transfer (ArtinGaloisProofs.AdmissiblePointExistence.spherical_twist₂ f (-t) hf) ?_ hτ
  filter_upwards [hf, ArtinGaloisProofs.AdmissiblePointExistence.eventually_satake_twist₂ f (-t),
    ArtinGaloisProofs.CuspFormCharacterTwist.sat_tw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) f.φ] with u ⟨b0, hb0⟩ htw hst b hb
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
  have h1 := htw b0 hb0
  have h2 := hst ϖ hϖ b0 hb0
  have e := ArtinGaloisProofs.e_tw.sat_unique (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)).cusp.ne hb h1
  rw [e]
  simp only [ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.cw_normCharacter_uniformizer t u hϖ] at h2
  exact h2

theorem localComponent_trivialTwist (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (hσ : ArtinGalois.Aut.Loc w f.φ σ) : ArtinGalois.Aut.Loc w (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-0)).φ σ := by
  refine ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.loc_transfer (ArtinGaloisProofs.AdmissiblePointExistence.spherical_twist₂ f (-0) hf) ?_ hσ
  filter_upwards [hf, ArtinGaloisProofs.AdmissiblePointExistence.eventually_satake_twist₂ f (-0)] with u ⟨b0, hb0⟩ htw b hb
  have e := ArtinGaloisProofs.e_tw.sat_unique (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-0)).cusp.ne hb (htw b0 hb0)
  rw [e]
  have hm : (b0.map fun z => (RamanujanSelberg.q u : ℂ) ^ (((-0 : ℝ) : ℂ) * Complex.I) * z) = b0 := by simp
  rw [hm]
  exact hb0
end loc

theorem sum_tw {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (V W : ∀ i, LocalCorrespondence.WD x (d i)) (s : ι → ℂ)
    (U : LocalCorrespondence.WD x n) (h : LocalCorrespondence.WD.IsSum W 0 U) (Y : ∀ i, GL (Fin (d i)) ℂ)
    (hN : ∀ i, (W i).N * (Y i).val = (Y i).val * (V i).N)
    (hρ : ∀ i g, (W i).ρ g * (Y i).val = LocalCorrespondence.LF.nrm (s i) g • ((Y i).val * (V i).ρ g)) : LocalCorrespondence.WD.IsSum V s U := by
  obtain ⟨hn, j, hr, hj⟩ := h
  refine ⟨hn, fun i => j i * (Y i).val, ?_, fun i => ⟨?_, fun g => ?_⟩⟩
  · rw [← hr]
    congr 1
    funext i
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 fun v => ⟨Matrix.mulVec (Y i)⁻¹.val v, by simp [Matrix.mulVec_mulVec]⟩
  · rw [← Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc, hN i, Matrix.mul_assoc]
  · have h0 : LocalCorrespondence.LF.nrm ((0 : ι → ℂ) i) g = 1 := by simp [LocalCorrespondence.LF.nrm]
    rw [← Matrix.mul_assoc, (hj i).2 g, h0, one_smul, Matrix.mul_assoc, hρ i g, Matrix.mul_smul,
      Matrix.mul_assoc]

end ArtinGaloisProofs.TwistedLocalComponents
