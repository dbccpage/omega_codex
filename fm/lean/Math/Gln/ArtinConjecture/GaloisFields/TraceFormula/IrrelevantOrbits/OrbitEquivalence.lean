import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.NoncontributingOrbit
import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.OrbitMoves
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

def cc (k : Fld) [NumberField k] [IsCMField k] : k →+* k := (IsCMField.complexConj k : k →+* k)
theorem cbar_eq_map_cc {N : ℕ} (A : Matrix (Fin N) (Fin N) k) : conjMatrix₂ A = A.map (cc k) := rfl
theorem cc_apply (x : k) : cc k x = IsCMField.complexConj k x := rfl

theorem orb_refl (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : s ∈ Orb g s := by
  refine ⟨1, 1, 1, ⟨fun i => Matrix.one_apply_eq i, fun i j h => Matrix.one_apply_ne (ne_of_lt h).symm⟩,
    mul_one 1, by simp, ?_⟩
  rw [cbar_eq_map_cc, Matrix.map_one _ (map_zero _) (map_one _)]; simp

theorem orb_symm (g : GlobalChoices k) {N : ℕ} {s s' : g.RationalSymmetricSpaceModCenter N} (h : s' ∈ Orb g s) : s ∈ Orb g s' := by
  obtain ⟨u, v, z, hu, hvu, hz, he⟩ := h
  rw [cbar_eq_map_cc] at he
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  refine ⟨v, u, z⁻¹, unitri_inv hu hvu, huv, ?_, ?_⟩
  · rw [map_inv₀, ← mul_inv, hz, inv_one]
  · rw [cbar_eq_map_cc, back hvu he, smul_smul, inv_mul_cancel₀ hz0, one_smul]

theorem orb_trans (g : GlobalChoices k) {N : ℕ} {s s' s'' : g.RationalSymmetricSpaceModCenter N} (h : s' ∈ Orb g s) (h' : s'' ∈ Orb g s') :
    s'' ∈ Orb g s := by
  obtain ⟨u, v, z, hu, hvu, hz, he⟩ := h
  obtain ⟨u', v', z', hu', hvu', hz', he'⟩ := h'
  rw [cbar_eq_map_cc] at he he'
  refine ⟨u * u', v' * v, z * z', unitri_mul hu hu', ?_, ?_, ?_⟩
  · calc v' * v * (u * u') = v' * (v * u) * u' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hvu, Matrix.mul_one, hvu']
  · rw [map_mul]
    calc z * z' * (IsCMField.complexConj k z * IsCMField.complexConj k z')
        = (z * IsCMField.complexConj k z) * (z' * IsCMField.complexConj k z') := by ring
      _ = 1 := by rw [hz, hz', mul_one]
  · rw [cbar_eq_map_cc, Matrix.map_mul]
    calc v' * v * representativeRationalMatrix g s * ((u.map (cc k)) * (u'.map (cc k)))
        = v' * (v * representativeRationalMatrix g s * u.map (cc k)) * u'.map (cc k) := by simp only [Matrix.mul_assoc]
      _ = (z * z') • representativeRationalMatrix g s'' := by
        rw [he, Matrix.mul_smul, Matrix.smul_mul, he', smul_smul]

instance countable_fld : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := k)

instance countable_SQ (g : GlobalChoices k) (N : ℕ) : Countable (g.RationalSymmetricSpaceModCenter N) := by
  have h0 : Countable (Matrix (Fin N) (Fin N) k) := by
    show Countable (Fin N → Fin N → k); infer_instance
  have h1 : Countable (GL (Fin N) k) :=
    Function.Injective.countable (f := fun x : GL (Fin N) k => x.val) fun a b h => Units.ext h
  have h2 : Countable (RationalGeneralLinear k N) := by
    have hs : Function.Surjective
        (Matrix.GeneralLinearGroup.map (n := Fin N) (algebraMap k (RamanujanSelberg.Ad k))).rangeRestrict :=
      MonoidHom.rangeRestrict_surjective _
    exact hs.countable
  unfold GlobalChoices.RationalSymmetricSpaceModCenter
  infer_instance

end ArtinGaloisProofs.NoncontributingOrbits
