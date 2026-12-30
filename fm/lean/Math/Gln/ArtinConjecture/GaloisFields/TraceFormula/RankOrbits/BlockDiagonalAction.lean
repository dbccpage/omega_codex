import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.BlockDiagonal
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA
variable {k : Fld} [NumberField k] [IsCMField k]

theorem act_mul (g : GlobalChoices k) {N : ℕ} (X u v : RamanujanSelberg.G k N) : g.act X (u * v) = g.act (g.act X u) v := by
  unfold GlobalChoices.act
  rw [bar_mul_g]
  group

theorem rankRepresentative_eq_blockAntidiagonal {N r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) :
    ((gQ (sCirc (cmComplexConjugation k) N r a.val) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) =
      adb N ((a.val⁻¹).map (algebraMap k (RamanujanSelberg.Ad k))) ((bar (cmComplexConjugation k) a.val).map (algebraMap k (RamanujanSelberg.Ad k))) := by
  have hsC : IsUnit (sCirc (cmComplexConjugation k) N r a.val) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (rankRepresentative_mem_symmetricSpace (cmComplexConjugation k) hN ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)))
  rw [val_adelicOfRational hsC]
  refine Matrix.ext fun i j => ?_
  simp only [sCirc, adb, of_apply, map_apply]
  split_ifs <;> simp

theorem basePoint_eq_antidiagBlock {N r : ℕ} (hN : 2 * r < N) :
    ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = adb (r := r) N 1 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [blockSwapMatrix, adb, of_apply, map_apply, one_apply, Fin.ext_iff]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> first | rfl | (exfalso; omega)

theorem blockDiagonalMatrix_inv_mul {N r : ℕ} (hN : 2 * r < N) (x : RamanujanSelberg.G k r) :
    dgM N ((x⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) 1 * dgM N (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) 1 = 1 := by
  rw [blockDiagonalMatrix_mul hN, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, blockDiagonalMatrix_one hN]

theorem bd_val {N r : ℕ} (hN : 2 * r < N) (x : RamanujanSelberg.G k r) :
    ((bd N r x : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = dgM N (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) 1 := by
  have hm : (of fun i j : Fin N => if h : i.val < r ∧ j.val < r then (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if i = j then (1 : RamanujanSelberg.Ad k) else 0) = dgM N (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) 1 := by
    refine Matrix.ext fun i j => ?_
    simp only [dgM, of_apply, one_apply, Fin.ext_iff]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> first | rfl | (exfalso; omega)
  unfold bd
  rw [hm]
  unfold GlobalChoices.un
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (blockDiagonalMatrix_inv_mul hN x)))]
  rfl

theorem bd_inv {N r : ℕ} (hN : 2 * r < N) (x : RamanujanSelberg.G k r) : (bd N r x)⁻¹ = bd N r x⁻¹ := by
  have h : bd N r x⁻¹ * bd N r x = 1 := by
    refine Units.ext ?_
    rw [Units.val_mul, bd_val hN, bd_val hN, blockDiagonalMatrix_inv_mul hN, Units.val_one]
  exact inv_eq_of_mul_eq_one_left h

theorem s0_val {N r : ℕ} (hN : 2 * r < N) :
    ((GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = adb (r := r) N 1 1 := by
  rw [basePoint_eq_antidiagBlock hN]
  unfold GlobalChoices.un
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse
    (show adb (r := r) N (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) 1 * adb N 1 1 = 1 by
      rw [antidiagBlock_mul_antidiagBlock hN, Matrix.one_mul, blockDiagonalMatrix_one hN])))]
  rfl

theorem bar_val (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) :
    ((g.bar x : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = (x : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)).map g.c.toRingHom := rfl

theorem act_rankRepresentative_blockDiagonal (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) {N r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (x₁ x₃ : AdelicUpperUnipotent k r)
    (y : RamanujanSelberg.G k N) :
    g.act (gQ (sCirc (cmComplexConjugation k) N r a.val)) (y * dg N r (x₁ : RamanujanSelberg.G k r) x₃) =
      g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))))
        (bd N r ((g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ * GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) *
          ((dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * y * dg N r (x₁ : RamanujanSelberg.G k r) x₃)) := by
  set d := dg N r (x₁ : RamanujanSelberg.G k r) x₃ with hd
  set ia := GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a with hia
  set A' := (g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ * ia * (x₁ : RamanujanSelberg.G k r) with hA'
  have hyd : y * d = d * (d⁻¹ * y * d) := by group
  rw [hyd, act_mul, act_mul g _ (bd N r A')]
  congr 1
  have h₁ := unitriangular_coe_of_mem_UA x₁.2
  have h₃ := unitriangular_coe_of_mem_UA x₃.2
  have hdv : (d : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = dgM N ((x₁ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ((x₃ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) :=
    (blockDiagonal_unitriangular_apply N r h₁ h₃).2
  suffices key : gQ (sCirc (cmComplexConjugation k) N r a.val) * g.bar d =
      d * ((bd N r A')⁻¹ * GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) * g.bar (bd N r A')) by
    unfold GlobalChoices.act
    rw [mul_assoc, key]
    group
  have e1 : (x₁ : RamanujanSelberg.G k r) * A'⁻¹ = ia⁻¹ * g.bar (x₃ : RamanujanSelberg.G k r) := by rw [hA']; group
  have e2 : (x₃ : RamanujanSelberg.G k r) * g.bar A' = g.bar ia * g.bar (x₁ : RamanujanSelberg.G k r) := by
    rw [hA', bar_mul_g, bar_mul_g, bar_inv_g, bar_bar_g g hcc]; group
  have via : ((ia⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = (a.val⁻¹).map (algebraMap k (RamanujanSelberg.Ad k)) := by
    rw [hia, ← map_inv]
    refine Matrix.ext fun i j => ?_
    rw [GeneralLinearGroup.map_apply, map_apply, Matrix.coe_units_inv]
  have vba : ((g.bar ia : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = (bar (cmComplexConjugation k) a.val).map (algebraMap k (RamanujanSelberg.Ad k)) := by
    refine Matrix.ext fun i j => ?_
    rw [bar_val, map_apply, hia, GeneralLinearGroup.map_apply, map_apply]
    exact g.hc.2 _
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, rankRepresentative_eq_blockAntidiagonal hN, bar_val, hdv, map_blockDiagonalMatrix, adb_mul_dgM hN,
    bd_inv hN, bd_val hN, s0_val hN, bar_val, bd_val hN, map_blockDiagonalMatrix, dgM_mul_adb hN, adb_mul_dgM hN, dgM_mul_adb hN]
  have e1v := congrArg (fun x : RamanujanSelberg.G k r => (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) e1
  have e2v := congrArg (fun x : RamanujanSelberg.G k r => (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) e2
  simp only [Units.val_mul] at e1v e2v
  rw [via, bar_val] at e1v
  rw [vba, bar_val, bar_val] at e2v
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, e1v, e2v]

end ArtinGaloisProofs.RankOrbits
