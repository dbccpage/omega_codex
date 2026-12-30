import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.UnipotentCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.Stability
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev ι (k : Fld) [NumberField k] (N : ℕ) : GL (Fin N) k →* RamanujanSelberg.G k N :=
  Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))

theorem act_mul (g : GlobalChoices k) {N : ℕ} (X a b : RamanujanSelberg.G k N) : g.act (g.act X a) b = g.act X (a * b) := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, _root_.mul_inv_rev, mul_assoc]

theorem adelicScalar_val_eq_smul_one {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N t : RamanujanSelberg.G k N).val = (t : RamanujanSelberg.Ad k) • (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := by
  ext i j
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, i.isLt, if_true, smul_eq_mul]
  split_ifs <;> simp

theorem adelicScalar_mul_comm₂ {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) (Y : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N t * Y = Y * RamanujanSelberg.blockScalarDiagonal N t := by
  ext1; rw [Units.val_mul, Units.val_mul, adelicScalar_val_eq_smul_one]; simp

theorem act_adelicScalar_mul (g : GlobalChoices k) {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) (X u : RamanujanSelberg.G k N) :
    g.act (RamanujanSelberg.blockScalarDiagonal N t * X) u = RamanujanSelberg.blockScalarDiagonal N t * g.act X u := by
  unfold GlobalChoices.act
  rw [← mul_assoc u⁻¹, ← adelicScalar_mul_comm₂ t u⁻¹]; simp only [mul_assoc]

theorem bar_bar (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  ext i j; simp [GlobalChoices.bar, hinv]

theorem act_mem_symmetricSpace₂ (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) {X : RamanujanSelberg.G k N} (hX : g.InAdelicSymmetricSpace X) (u : RamanujanSelberg.G k N) :
    g.InAdelicSymmetricSpace (g.act X u) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  have hb : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  have hi : ∀ a : RamanujanSelberg.G k N, g.bar a⁻¹ = (g.bar a)⁻¹ := fun a => map_inv _ a
  unfold GlobalChoices.act
  rw [hb, hb, hi, bar_bar g hinv]
  calc u⁻¹ * X * g.bar u * ((g.bar u)⁻¹ * g.bar X * u) = u⁻¹ * (X * g.bar X) * u := by group
    _ = 1 := by rw [hX]; group

theorem orbit_point_eq_scalar_mul_act_unitriangular (g : GlobalChoices k) {N : ℕ} {s₀ s : g.RationalSymmetricSpaceModCenter N} (h : s ∈ Orb g s₀) :
    ∃ U : GL (Fin N) k, ι k N U ∈ AdelicUpperUnipotent k N ∧ ∃ w : kˣ, w.val * IsCMField.complexConj k w.val = 1 ∧
      s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * g.act s₀.out.1.1 (ι k N U) := by
  obtain ⟨u, v, z, hu, hvu, hz, he⟩ := h
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let U : GL (Fin N) k := ⟨u, v, mul_eq_one_comm.mp hvu, hvu⟩
  refine ⟨U, Subgroup.subset_closure ⟨fun i j hij => by simp [U, hu.2 i j hij], fun i => by simp [U, hu.1 i]⟩,
    (Units.mk0 z hz0)⁻¹, ?_, ?_⟩
  · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
    rw [← mul_inv, hz, inv_one]
  · ext1
    rw [Units.val_mul, adelicScalar_val_eq_smul_one, ← rationalMatrix_map_eq_out]
    unfold GlobalChoices.act
    rw [Units.val_mul, Units.val_mul, ← rationalMatrix_map_eq_out]
    have hM : representativeRationalMatrix g s = z⁻¹ • (v * representativeRationalMatrix g s₀ * conjMatrix₂ u) := by
      rw [he, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    have hbar : (g.bar (ι k N U)).val = (conjMatrix₂ u).map (algebraMap k (RamanujanSelberg.Ad k)) := by
      ext i j; simp [GlobalChoices.bar, U, conjMatrix₂, g.hc.2]
    have hinvU : ((ι k N U)⁻¹).val = v.map (algebraMap k (RamanujanSelberg.Ad k)) := by
      rw [← map_inv]; rfl
    rw [hbar, hinvU, hM, Matrix.map_smul, Matrix.map_mul, Matrix.map_mul]
    · simp [Units.val_inv_eq_inv_val]
    · intro a; simp [Algebra.smul_def]
end ArtinGaloisProofs.NoncontributingOrbits
