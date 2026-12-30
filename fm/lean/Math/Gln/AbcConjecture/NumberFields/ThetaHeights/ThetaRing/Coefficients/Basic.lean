module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def coeffBase (g : ℕ) (p : SiegelIndex g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def coeffPoint (v : ℝ × (SiegelIndex g → ℝ)) : BaseIndex g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + coeffBase g p * I

theorem coeffPoint_mem (v : ℝ × (SiegelIndex g → ℝ)) : coeffPoint v ∈ baseOpen g := by
  change Siegel (siegelMatrix fun p => coeffPoint v (some p))
  refine ⟨isSymm_siegelMatrix _, ?_⟩
  have h1 : (siegelMatrix fun p => coeffPoint v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, siegelMatrix_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [coeffPoint, coeffBase, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, coeffPoint, coeffBase, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [coeffPoint, coeffBase, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def coeffIntegrand (M d : ℕ) (m : SiegelIndex g → ℤ) (F : BaseRing g) (v : ℝ × (SiegelIndex g → ℝ)) : ℂ :=
  smoothRing.extend F (coeffPoint v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + coeffBase g p * I) / (M : ℂ) ^ 2))

private theorem continuous_coeffIntegrand (M d : ℕ) (m : SiegelIndex g → ℤ) (F : BaseRing g) :
    Continuous (coeffIntegrand M d m F) := by
  have hP : Continuous (coeffPoint (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => smoothRing.extend F (coeffPoint v) :=
    (smoothRing.contDiffOn_extend F).continuousOn.comp_continuous hP coeffPoint_mem
  unfold coeffIntegrand
  fun_prop

private theorem coeffIntegrand_add (M d : ℕ) (m : SiegelIndex g → ℤ) (F G : BaseRing g) (v) :
    coeffIntegrand M d m (F + G) v = coeffIntegrand M d m F v + coeffIntegrand M d m G v := by
  have h := smoothRing.extend_coe (F + G) ⟨coeffPoint v, coeffPoint_mem v⟩
  simp only [coeffIntegrand, h, smoothRing.extend_coe F ⟨coeffPoint v, coeffPoint_mem v⟩,
    smoothRing.extend_coe G ⟨coeffPoint v, coeffPoint_mem v⟩]
  change ((F : baseOpen g → ℂ) _ + (G : baseOpen g → ℂ) _) * _ * _ = _
  ring

private theorem coeffIntegrand_smul (M d : ℕ) (m : SiegelIndex g → ℤ) (c : ℂ) (F : BaseRing g) (v) :
    coeffIntegrand M d m (c • F) v = c * coeffIntegrand M d m F v := by
  have h := smoothRing.extend_coe (c • F) ⟨coeffPoint v, coeffPoint_mem v⟩
  simp only [coeffIntegrand, h, smoothRing.extend_coe F ⟨coeffPoint v, coeffPoint_mem v⟩]
  change (c * (F : baseOpen g → ℂ) _) * _ * _ = _
  ring

def seriesCoeff (M d : ℕ) (m : SiegelIndex g → ℤ) : BaseRing g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (SiegelIndex g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : SiegelIndex g → ℝ) (fun _ => (M : ℝ) ^ 2),
      coeffIntegrand M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : SiegelIndex g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [coeffIntegrand_add]
    rw [MeasureTheory.integral_add ((continuous_coeffIntegrand M d m F).continuousOn.integrableOn_compact hK)
      ((continuous_coeffIntegrand M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [coeffIntegrand_smul, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end AbcNumberFields.ThetaHeights
