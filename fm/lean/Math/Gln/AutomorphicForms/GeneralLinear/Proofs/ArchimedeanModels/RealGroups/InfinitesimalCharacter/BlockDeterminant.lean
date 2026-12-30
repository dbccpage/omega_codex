import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals

open Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions RamanujanSelberg

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}

theorem exp_sq0 (X : Matrix (Fin n) (Fin n) 𝕜) (h : X * X = 0) : NormedSpace.exp X = 1 + X := by
  have h0 := congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (Fin n) (Fin n) 𝕜)) X
  rw [h0, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 + r := ⟨m - 2, by simp at hm; omega⟩
    rw [pow_add, pow_two, h, zero_mul, smul_zero]

theorem ex_hi (c : 𝕜) (b : Fin l) (t : ℝ) :
    ∃ u : Fin 1 → Fin l → 𝕜, (Matrix.isUnit_exp ((t : 𝕜) • single (i0 : Fin (1 + l)) (lw b) c)).unit = hi u := by
  refine ⟨fun _ b' => if b' = b then (t : 𝕜) * c else 0, Units.ext ?_⟩
  have hne : (lw b : Fin (1 + l)) ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [ArchimedeanModels.lw, i0] at this
  rw [IsUnit.unit_spec, exp_sq0 _ (by rw [smul_mul_smul_comm, single_mul_single_of_ne _ _ _ _ hne, smul_zero])]
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  all_goals simp [hi, i0, ArchimedeanModels.lw, single_apply, one_apply, Fin.ext_iff]
  · rw [if_neg (by omega), zero_add, RCLike.real_smul_eq_coe_mul]
    simp only [eq_comm]
  · intro h; omega

theorem exists_exp_single_eq_block (c : 𝕜) (t : ℝ) :
    ∃ τ : GL (Fin 1) 𝕜, (Matrix.isUnit_exp ((t : 𝕜) • single (i0 : Fin (1 + l)) i0 c)).unit = bl τ 1 := by
  refine ⟨(Matrix.isUnit_exp ((t : 𝕜) • single (0 : Fin 1) 0 c)).unit, Units.ext ?_⟩
  have e1 : (t : 𝕜) • single (i0 : Fin (1 + l)) i0 c = diagonal (Pi.single i0 ((t : 𝕜) * c)) := by
    rw [smul_single, smul_eq_mul, diagonal_single]
  have e2 : (t : 𝕜) • single (0 : Fin 1) 0 c = diagonal (Pi.single 0 ((t : 𝕜) * c)) := by
    rw [smul_single, smul_eq_mul, diagonal_single]
  have p1 : ∀ (v : Fin (1 + l) → 𝕜) i, NormedSpace.exp v i = NormedSpace.exp (v i) := fun v i => congrFun (Pi.exp_def v) i
  have p2 : ∀ (v : Fin 1 → 𝕜) i, NormedSpace.exp v i = NormedSpace.exp (v i) := fun v i => congrFun (Pi.exp_def v) i
  show _ = reindex finSumFinEquiv finSumFinEquiv (fromBlocks _ 0 0 _)
  rw [IsUnit.unit_spec, IsUnit.unit_spec, e1, e2, Matrix.exp_diagonal, Matrix.exp_diagonal]
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  all_goals simp [i0, diagonal_apply, one_apply, Fin.ext_iff, p1, p2]
  · obtain rfl := Subsingleton.elim i 0
    simp
  · intro h; omega

theorem block_mul_rowUnipotent_comm (d : GL (Fin l) 𝕜) (u : Fin 1 → Fin l → 𝕜) : ∃ u', bl (1 : GL (Fin 1) 𝕜) d * hi u = hi u' * bl 1 d := by
  refine ⟨fun x z => (of u * d⁻¹.val) x z, Units.ext ?_⟩
  have : (of fun x z => (of u * d⁻¹.val) x z) * d.val = of u := by
    show of u * d⁻¹.val * d.val = _
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have this' : (of fun x z => (of u * (d.val)⁻¹) x z) * d.val = of u := by simpa using this
  simp [hi, bl, Matrix.fromBlocks_multiply, this']

theorem block_one_comm (d : GL (Fin l) 𝕜) (τ : GL (Fin 1) 𝕜) : bl (1 : GL (Fin 1) 𝕜) d * bl τ 1 = bl τ 1 * bl 1 d :=
  Units.ext (by simp [bl, Matrix.fromBlocks_multiply])

theorem dt_bl_eq_mul (τ : GL (Fin 1) 𝕜) (d : GL (Fin l) 𝕜) : dt (bl τ d) = dt τ * dt d :=
  Units.ext (by simp [dt, bl, Matrix.det_fromBlocks_zero₂₁])

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
