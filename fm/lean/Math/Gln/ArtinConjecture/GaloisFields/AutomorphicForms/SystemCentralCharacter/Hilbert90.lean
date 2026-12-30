import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.FiniteInfiniteSplitting
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem h90 (g : GlobalChoices k) (y : kˣ) (hy : (y : k) * IsCMField.complexConj k (y : k) = 1) :
    ∃ a : kˣ, IsCMField.complexConj k (a : k) = y * a := by
  by_cases h : (1 : k) + IsCMField.complexConj k (y : k) = 0
  · have hc : IsCMField.complexConj k (y : k) = -1 := by linear_combination h
    have hy' : (y : k) = -1 := by
      have h2 := hy
      rw [hc] at h2
      linear_combination -h2
    refine ⟨Units.mk0 g.G.δ g.G.δne, ?_⟩
    simp only [Units.val_mk0, hy']
    rw [← g.hG, g.G.δσ]
    ring
  · refine ⟨Units.mk0 _ h, ?_⟩
    simp only [Units.val_mk0, map_add, map_one, IsCMField.complexConj_apply_apply]
    linear_combination (-1 : k) * hy

theorem bar_dia_val_eq_scalar_complexConj (g : GlobalChoices k) (N : ℕ) (a : kˣ) :
    (g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a))).val =
      Matrix.scalar (Fin N) (algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k (a : k))) := by
  ext i j
  simp [GlobalChoices.bar, scalar_val_eq_matrix_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [g.hc.2]

theorem scalarGL_mul_eq_act_scalarGL (g : GlobalChoices k) {N : ℕ} (s : RamanujanSelberg.G k N) (a y : kˣ) (h : IsCMField.complexConj k (a : k) = y * a) :
    RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom y) * s =
      g.act s (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a)) := by
  unfold GlobalChoices.act
  rw [scalarGL_inv]
  ext1
  simp only [Units.val_mul, scalar_val_eq_matrix_scalar, bar_dia_val_eq_scalar_complexConj]
  rw [mul_assoc, ← (Matrix.scalar_commute _ (fun _ => Commute.all _ _) s.val).eq, ← mul_assoc, ← map_mul]
  congr 2
  have hu := Units.inv_mul (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a)
  rw [Units.coe_map] at hu
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hu ⊢
  rw [h, map_mul, mul_left_comm, hu, mul_one]
  rfl

theorem blockSwapMatrix_zero (N : ℕ) : (blockSwapMatrix N 0 : Matrix (Fin N) (Fin N) k) = 1 := by
  ext i j
  simp [blockSwapMatrix, Matrix.one_apply]

theorem adelicUnit_one₂ {N : ℕ} : GlobalChoices.un (k := k) (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = 1 := by
  unfold GlobalChoices.un
  rw [dif_pos isUnit_one]
  ext1
  rfl

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
  {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem exists_ne (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) :
    ∃ s, g.InAdelicSymmetricSpace s ∧ S.Φa s ≠ 0 ∧ S.Φf i 0 s ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : ∀ s, g.InAdelicSymmetricSpace s → (S.Φa * S.Φf i 0) s = 0 := fun s hs => by
    by_cases ha : S.Φa s = 0
    · simp [ha]
    · simp [hc s hs ha]
  have h1 : g.InAdelicSymmetricSpace (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) 0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k).map
      (algebraMap k (RamanujanSelberg.Ad k)))) := by
    rw [blockSwapMatrix_zero, Matrix.map_one _ (map_zero _) (map_one _), adelicUnit_one₂]
    exact one_mem_symmetricSpace g
  have key : g.H (2 * n + 1) 0 (S.Φa * S.Φf i 0) ab 1 = 0 := by
    unfold GlobalChoices.H
    rw [MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_), mul_zero]
    simp only [Pi.zero_apply]
    rw [h0 _ (mem_symmetricSpace_act₃ g h1 _), zero_mul]
  have := S.norm i
  rw [key] at this
  exact zero_ne_one this

end ArtinGaloisProofs.SystemCentralCharacter
