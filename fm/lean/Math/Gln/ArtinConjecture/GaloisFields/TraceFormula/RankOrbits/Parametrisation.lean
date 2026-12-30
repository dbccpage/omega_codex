import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.OrbitPoint
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def RankOrbitPointOnQuotient {r : ℕ} (a : GL (Fin r) k) : RankSectionQuotient k N r → Matrix (Fin N) (Fin N) k :=
  Quot.lift (fun y => RankOrbitPoint a y.1) (fun y y' h => by
    obtain ⟨w, hw, e⟩ := h
    show RankOrbitPoint a y.1 = RankOrbitPoint a y'.1
    rw [e]; exact (Mm_stabiliser_mul a hw y.2).symm)

theorem Mq_eq_Mm_out {r : ℕ} (a : GL (Fin r) k) (q : RankSectionQuotient k N r) : RankOrbitPointOnQuotient a q = RankOrbitPoint a q.out.1 := by
  conv_lhs => rw [← Quot.out_eq q]
  rfl

theorem inS_Mq {r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (q : RankSectionQuotient k N r) : InSymmetricSpace (cmComplexConjugation k) (RankOrbitPointOnQuotient a q) := by
  rw [Mq_eq_Mm_out]; exact inS_Mm hN a q.out.2

theorem isUnit_Mq {r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (q : RankSectionQuotient k N r) : IsUnit (RankOrbitPointOnQuotient a q) := by
  rw [Mq_eq_Mm_out]; exact isUnit_Mm hN a q.out.2

def pt (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (q : RankSectionQuotient k N r) : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
  ⟨⟨gQ (RankOrbitPointOnQuotient a q), adelicOfRational_mem_rationalGL (isUnit_Mq hN a q)⟩, adelicOfRational_mem_symmetricSpace g (inS_Mq hN a q)⟩

def Psi (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (p : GL (Fin r) k × RankSectionQuotient k N r) : g.RationalSymmetricSpaceModCenter N :=
  Quot.mk _ (pt g hN p.1 p.2)

theorem eq_of_gQ_eq_of_isUnit {M M' : Matrix (Fin N) (Fin N) k} (h : IsUnit M) (h' : IsUnit M') (e : gQ M = gQ M') : M = M' := by
  refine Matrix.ext fun i j => NumberField.AdeleRing.algebraMap_injective (𝓞 k) k ?_
  have := congrArg (fun x : RamanujanSelberg.G k N => (x : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) e
  rw [val_adelicOfRational h, val_adelicOfRational h'] at this
  exact this

theorem out_eq_adelicOfRational_rationalMatrix (g : GlobalChoices k) (s : g.RationalSymmetricSpaceModCenter N) : s.out.1.1 = gQ (representativeRationalMatrix g s) := by
  have hR := (MonoidHom.mem_range.mp s.out.1.2).choose_spec
  have hu : IsUnit (representativeRationalMatrix g s) := Units.isUnit _
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_adelicOfRational hu, ← hR, GeneralLinearGroup.map_apply]
  rfl

theorem rationalMatrix_parametrisation_eq_smul (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (p : GL (Fin r) k × RankSectionQuotient k N r) :
    ∃ z : kˣ, (z : k) * IsCMField.complexConj k z = 1 ∧ representativeRationalMatrix g (Psi g hN p) = (z : k) • RankOrbitPointOnQuotient p.1 p.2 ∧
      (Psi g hN p).out.1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * gQ (RankOrbitPointOnQuotient p.1 p.2) := by
  obtain ⟨z, hz⟩ := out_rel g (pt g hN p.1 p.2)
  have hu := isUnit_Mq hN p.1 p.2
  have hzu : IsUnit ((z : k) • RankOrbitPointOnQuotient p.1 p.2) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_smul]; exact (z.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  have hz' : (Psi g hN p).out.1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * gQ (RankOrbitPointOnQuotient p.1 p.2) := hz
  refine ⟨z, ?_, rationalMatrix_eq_of_out_eq g _ hzu (by rw [hz', gQ_smul_eq_dia_mul hu]; rfl), hz'⟩
  have hS : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * gQ (RankOrbitPointOnQuotient p.1 p.2)) := by rw [← hz']; exact (Psi g hN p).out.2
  exact mul_complexConj_eq_one_of_inS_dia_mul g (by omega) (adelicOfRational_mem_symmetricSpace g (inS_Mq hN p.1 p.2)) hS

theorem Psi_mem (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (p : GL (Fin r) k × RankSectionQuotient k N r) : Psi g hN p ∈ RkSet g N r := by
  obtain ⟨z, hz, hM, -⟩ := rationalMatrix_parametrisation_eq_smul g hN p
  set y := (p.2.out : {y : Matrix (Fin N) (Fin N) k // IsRankSectionMatrix N r y}).1 with hy
  have hyb : IsRankSectionMatrix N r y := p.2.out.2
  refine ⟨y⁻¹, y, z, p.1.val, unitri_inv hyb.1 (inv_mul_of_isRankSectionMatrix hyb), mul_inv_of_isRankSectionMatrix hyb, hz,
    (Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit, ?_⟩
  show y * representativeRationalMatrix g (Psi g hN p) * conjMatrix₂ y⁻¹ = (z : k) • sCirc (cmComplexConjugation k) N r p.1.val
  have h1 : conjMatrix₂ y * conjMatrix₂ y⁻¹ = 1 := by rw [← conjMatrix_mul_eq, mul_inv_of_isRankSectionMatrix hyb, conjMatrix_one_eq]
  rw [hM, Mq_eq_Mm_out, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  unfold RankOrbitPoint
  calc y * (y⁻¹ * sCirc (cmComplexConjugation k) N r p.1.val * conjMatrix₂ y) * conjMatrix₂ y⁻¹
      = (y * y⁻¹) * sCirc (cmComplexConjugation k) N r p.1.val * (conjMatrix₂ y * conjMatrix₂ y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_inv_of_isRankSectionMatrix hyb, h1, Matrix.one_mul, Matrix.mul_one]

end ArtinGaloisProofs.RankOrbits
