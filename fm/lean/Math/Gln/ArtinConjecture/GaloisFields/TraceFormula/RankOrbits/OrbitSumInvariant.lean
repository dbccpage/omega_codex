import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.ProductFormula
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem exists_unitriangular_of_rational_unipotent {N : ℕ} {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (hu : γ ∈ AdelicUpperUnipotent k N) :
    ∃ G : Matrix (Fin N) (Fin N) k, IsUpperUnitriangular₆ G ∧ γ = gQ G := by
  obtain ⟨G, hG⟩ := hγ
  have hut := unitriangular_coe_of_mem_UA hu
  have hGv : (γ : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = (G : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) := by
    rw [← hG]; refine Matrix.ext fun i j => ?_; rw [GeneralLinearGroup.map_apply]; rfl
  refine ⟨G, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · apply NumberField.AdeleRing.algebraMap_injective (𝓞 k) k
    have := hut.1 i
    rw [hGv, map_apply] at this
    rw [this, map_one]
  · apply NumberField.AdeleRing.algebraMap_injective (𝓞 k) k
    have := hut.2 i j hij
    rw [hGv, map_apply] at this
    rw [this, map_zero]
  · refine Units.ext ?_
    rw [val_adelicOfRational (Units.isUnit G), hGv]

theorem rationalMatrix_mk_eq_smul (g : GlobalChoices k) {N : ℕ} (hN : 0 < N) (x : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) {X : Matrix (Fin N) (Fin N) k}
    (hX : InSymmetricSpace (cmComplexConjugation k) X) (hx : x.1.1 = gQ X) :
    ∃ z : kˣ, (z : k) * IsCMField.complexConj k z = 1 ∧ representativeRationalMatrix g (Quot.mk _ x : g.RationalSymmetricSpaceModCenter N) = (z : k) • X ∧
      (Quot.mk _ x : g.RationalSymmetricSpaceModCenter N).out.1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * gQ X := by
  obtain ⟨z, hz⟩ := out_rel g x
  rw [hx] at hz
  have hu : IsUnit X := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hX)
  have hzu : IsUnit ((z : k) • X) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_smul]; exact (z.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  refine ⟨z, ?_, rationalMatrix_eq_of_out_eq g _ hzu (by rw [hz, gQ_smul_eq_dia_mul hu]; rfl), hz⟩
  have hS : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * gQ X) := by rw [← hz]; exact (Quot.mk _ x : g.RationalSymmetricSpaceModCenter N).out.2
  exact mul_complexConj_eq_one_of_inS_dia_mul g hN (adelicOfRational_mem_symmetricSpace g hX) hS

def trP (g : GlobalChoices k) {N : ℕ} {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1) (s : g.RationalSymmetricSpaceModCenter N) :
    {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
  ⟨⟨gQ (Gi * representativeRationalMatrix g s * conjMatrix₂ G), adelicOfRational_mem_rationalGL ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse
      (ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj (cmComplexConjugation k) (rationalMatrix_mem_symmetricSpace_complexConj g s) ⟨hG, unitri_inv hG hGi, hGi, mul_eq_one_comm.mp hGi⟩)))⟩,
    adelicOfRational_mem_symmetricSpace g (ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj (cmComplexConjugation k) (rationalMatrix_mem_symmetricSpace_complexConj g s) ⟨hG, unitri_inv hG hGi, hGi, mul_eq_one_comm.mp hGi⟩)⟩

theorem twistedConj_rationalMatrix_mem_symmetricSpace (g : GlobalChoices k) {N : ℕ} {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1) (s : g.RationalSymmetricSpaceModCenter N) :
    InSymmetricSpace (cmComplexConjugation k) (Gi * representativeRationalMatrix g s * conjMatrix₂ G) :=
  ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj (cmComplexConjugation k) (rationalMatrix_mem_symmetricSpace_complexConj g s) ⟨hG, unitri_inv hG hGi, hGi, mul_eq_one_comm.mp hGi⟩

theorem tr_mem (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1)
    (s : g.RationalSymmetricSpaceModCenter N) (hs : s ∈ RkSet g N r) : (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N) ∈ RkSet g N r := by
  obtain ⟨z, hz, hM, -⟩ := rationalMatrix_mk_eq_smul g hN (trP g hG hGi s) (twistedConj_rationalMatrix_mem_symmetricSpace g hG hGi s) rfl
  have hGG : G * Gi = 1 := mul_eq_one_comm.mp hGi
  have hb : conjMatrix₂ G * conjMatrix₂ Gi = 1 := by rw [← conjMatrix_mul_eq, hGG, conjMatrix_one_eq]
  have h : G * representativeRationalMatrix g (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N) * conjMatrix₂ Gi = (z : k) • representativeRationalMatrix g s := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc G * (Gi * representativeRationalMatrix g s * conjMatrix₂ G) * conjMatrix₂ Gi = (G * Gi) * representativeRationalMatrix g s * (conjMatrix₂ G * conjMatrix₂ Gi) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGG, hb, Matrix.one_mul, Matrix.mul_one]
  exact inUnipotentCentreOrbit_pull (unitri_inv hG hGi) hGG hz h hs

theorem tr_val (g : GlobalChoices k) {N : ℕ} (hN : 0 < N) (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1) (s : g.RationalSymmetricSpaceModCenter N) (u : RamanujanSelberg.G k N) :
    Φ (g.act (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N).out.1.1 u) = Φ (g.act s.out.1.1 (gQ G * u)) := by
  obtain ⟨z, hz, -, hout⟩ := rationalMatrix_mk_eq_smul g hN (trP g hG hGi s) (twistedConj_rationalMatrix_mem_symmetricSpace g hG hGi s) rfl
  rw [hout, act_scalar_mul_eq_scalar_mul_act, hZ _ z (act_mem_symmetricSpace_of_mem g hcc (adelicOfRational_mem_symmetricSpace g (twistedConj_rationalMatrix_mem_symmetricSpace g hG hGi s)) u) hz,
    act_split g (S := representativeRationalMatrix g s) (Units.isUnit _) hGi u, out_eq_adelicOfRational_rationalMatrix]

theorem tr_tr (g : GlobalChoices k) {N : ℕ} (hN : 0 < N) {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1)
    (s : g.RationalSymmetricSpaceModCenter N) :
    (Quot.mk _ (trP g (unitri_inv hG hGi) (mul_eq_one_comm.mp hGi) (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N)) : g.RationalSymmetricSpaceModCenter N) = s := by
  obtain ⟨z, hz, hM, -⟩ := rationalMatrix_mk_eq_smul g hN (trP g hG hGi s) (twistedConj_rationalMatrix_mem_symmetricSpace g hG hGi s) rfl
  have hGG : G * Gi = 1 := mul_eq_one_comm.mp hGi
  have hb : conjMatrix₂ G * conjMatrix₂ Gi = 1 := by rw [← conjMatrix_mul_eq, hGG, conjMatrix_one_eq]
  have hu : IsUnit (representativeRationalMatrix g s) := Units.isUnit _
  conv_rhs => rw [← Quot.out_eq s]
  symm
  apply Quot.sound
  refine ⟨z, ?_⟩
  show gQ (G * representativeRationalMatrix g (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N) * conjMatrix₂ Gi) = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s.out.1.1
  rw [out_eq_adelicOfRational_rationalMatrix]
  show gQ (G * representativeRationalMatrix g (Quot.mk _ (trP g hG hGi s) : g.RationalSymmetricSpaceModCenter N) * conjMatrix₂ Gi) =
    RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * gQ (representativeRationalMatrix g s)
  rw [← gQ_smul_eq_dia_mul hu, hM, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  calc G * (Gi * representativeRationalMatrix g s * conjMatrix₂ G) * conjMatrix₂ Gi = (G * Gi) * representativeRationalMatrix g s * (conjMatrix₂ G * conjMatrix₂ Gi) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hGG, hb, Matrix.one_mul, Matrix.mul_one]

def trE (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) {G Gi : Matrix (Fin N) (Fin N) k} (hG : IsUpperUnitriangular₆ G) (hGi : Gi * G = 1) :
    RkSet g N r ≃ RkSet g N r where
  toFun s := ⟨Quot.mk _ (trP g hG hGi s.1), tr_mem g hN hG hGi s.1 s.2⟩
  invFun s := ⟨Quot.mk _ (trP g (unitri_inv hG hGi) (mul_eq_one_comm.mp hGi) s.1),
    tr_mem g hN (unitri_inv hG hGi) (mul_eq_one_comm.mp hGi) s.1 s.2⟩
  left_inv s := Subtype.ext (tr_tr g hN hG hGi s.1)
  right_inv s := Subtype.ext (by
    have := tr_tr g hN (unitri_inv hG hGi) (mul_eq_one_comm.mp hGi) s.1
    exact this)

theorem orbit_inv (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (hu : γ ∈ AdelicUpperUnipotent k N) (u : RamanujanSelberg.G k N) :
    ∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 (γ * u)) = ∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 u) := by
  obtain ⟨G, hG, rfl⟩ := exists_unitriangular_of_rational_unipotent hγ hu
  have hGi : G⁻¹ * G = 1 := nonsing_inv_mul G (by rw [det_eq_one_of_isUnitriangularOverRing (R := k) ⟨hG.1, hG.2⟩]; exact isUnit_one)
  rw [← (trE g (r := r) hN hG hGi).tsum_eq (fun s : RkSet g N r => Φ (g.act s.1.out.1.1 u))]
  congr 1
  funext s
  exact (tr_val g hN hcc Φ hZ hG hGi s.1 u).symm

end ArtinGaloisProofs.RankOrbits
