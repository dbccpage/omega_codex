import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section ring
variable {R : Type} [CommRing R] {n i l : ℕ}
theorem transposeInv_partialScalar₃ (i : ℕ) (z : Rˣ) : transposeInverse₃ (blockScalarDiagonal i z : GL (Fin n) R) = blockScalarDiagonal i z⁻¹ := by
  apply Units.ext; ext a b
  by_cases h : a = b
  · subst h; by_cases hi : a.val < i <;> simp [transposeInverse₃, blockScalarDiagonal, hi]
  · have h' : b ≠ a := fun e => h e.symm
    simp [transposeInverse₃, blockScalarDiagonal, h]
theorem fullRank_subgroup_condition (γ : GL (Fin n) R) : IsUnipotentFromRow n γ := fun a _ h _ => absurd a.2 (not_lt.2 h)
theorem continuous_transposeInv₅ [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (transposeInverse₃ : GL (Fin n) R → GL (Fin n) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
  · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
theorem continuous_blockDiag [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : GL (Fin i) R × GL (Fin l) R => bl p.1 p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd)) _ _
  · exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_coe_inv.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)) _ _
end ring

variable {k : Type} [Field k] [NumberField k] {n i l : ℕ}

theorem logNormDet_mul₅ (hl : IdeleLogNormProperties k) (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, hl.mul]
theorem logNormDet_rational₃ (hl : IdeleLogNormProperties k) (γ : GL (Fin n) k) : lnd (rat γ : G k n) = 0 := by
  unfold lnd rat; rw [Matrix.GeneralLinearGroup.map_det]; exact hl.rat _
theorem cont_det : Continuous (GeneralLinearGroup.det : G k n → (Ad k)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩
theorem continuous_logNormDet₄ (hl : IdeleLogNormProperties k) : Continuous (lnd : G k n → ℝ) := hl.cont.comp cont_det
theorem transposeInv_rational (γ : GL (Fin n) k) : transposeInverse₃ (rat γ : G k n) = rat (transposeInverse₃ γ) := by
  apply Units.ext; ext i j; rfl
theorem measurableSet_logNormDet_mem (hl : IdeleLogNormProperties k) (s : Set ℝ) (hs : MeasurableSet s) : MeasurableSet {g : G k n | lnd g ∈ s} :=
  (continuous_logNormDet₄ hl).measurable hs

theorem norm_ex (u t : ℝ) (m : ℕ) : ‖exp (-((u : ℂ) + m / 2) * (t : ℂ))‖ = Real.exp (-(u + m / 2) * t) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem th_rat (hb : BlockMatrixIdentities (Ad k) i l) {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (hP : PP z c Θ) (γ : GL (Fin i) k) (γ' : GL (Fin l) k)
    (a : G k i) (d : G k l) : Θ (bl (rat γ * a) (rat γ' * d)) = Θ (bl a d) := by
  rw [hb.mul.2, hP.2.1]

theorem continuous_blockPairingIntegrand (hl : IdeleLogNormProperties k) (y : ℝ) {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (he : Continuous e) (hΘ : Continuous Θ) :
    Continuous fun p : G k l × G k i => dnI y e Θ p.1 p.2 := by
  unfold dnI
  refine ((hΘ.comp (continuous_blockDiag.comp (continuous_snd.prodMk continuous_fst))).mul ?_).mul (he.comp (continuous_transposeInv₅.comp continuous_snd))
  exact continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ((continuous_logNormDet₄ hl).comp continuous_snd)))

theorem bound (hh1 : AdelicHeightRules k i) (hh2 : AdelicHeightRules k l) (hh3 : AdelicHeightRules k (i + l)) (hb : BlockMatrixIdentities (Ad k) i l) (r : ℕ) (w y : ℝ) {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ}
    {e : G k i → ℂ} (hΘ : HasModerateGrowthOfOrder r Θ) (hP : PP z c Θ) (hr : IsRapidlyDecreasingOnBands (e ∘ transposeInverse₃)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ C * hh d ^ r := by
  obtain ⟨C1, h1⟩ := hΘ.2
  obtain ⟨C2, h2⟩ := hr r 0 w
  refine ⟨|C1| * Real.exp (|y + l / 2| * |w|) * |C2|, by positivity, fun d a ha => ?_⟩
  obtain ⟨γ, hγ⟩ := h2 a ha
  have p1 : 0 < hh (rat γ * a) := lt_of_lt_of_le one_pos (hh1.one _).1
  have p2 : 0 < hh d := lt_of_lt_of_le one_pos (hh2.one _).1
  have e1 : ‖Θ (bl a d)‖ ≤ |C1| * (hh (rat γ * a) ^ r * hh d ^ r) := by
    have := th_rat hb hP γ 1 a d
    rw [map_one, one_mul] at this
    rw [← this, ← mul_pow]
    refine (h1 _).trans ?_
    have h3 : hh (bl (rat γ * a) d) ^ r ≤ (hh (rat γ * a) * hh d) ^ r :=
      pow_le_pow_left₀ (le_trans zero_le_one (hh3.one _).1) (hh1.bl l _ d) r
    exact (mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (le_trans zero_le_one (hh3.one _).1) r)).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  have e2 : ‖exp (-((y : ℂ) + l / 2) * (lnd a : ℂ))‖ ≤ Real.exp (|y + l / 2| * |w|) := by
    rw [norm_ex]; apply Real.exp_le_exp.2
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg ha.1]; exact ha.2.trans (le_abs_self _)
  have e3 : ‖e (transposeInverse₃ a)‖ * hh (rat γ * a) ^ r ≤ |C2| := hγ.trans (le_abs_self _)
  unfold dnI
  rw [norm_mul, norm_mul]
  calc ‖Θ (bl a d)‖ * ‖exp (-((y : ℂ) + l / 2) * (lnd a : ℂ))‖ * ‖e (transposeInverse₃ a)‖
      ≤ |C1| * (hh (rat γ * a) ^ r * hh d ^ r) * Real.exp (|y + l / 2| * |w|) * ‖e (transposeInverse₃ a)‖ := by gcongr
    _ = |C1| * Real.exp (|y + l / 2| * |w|) * (‖e (transposeInverse₃ a)‖ * hh (rat γ * a) ^ r) * hh d ^ r := by ring
    _ ≤ |C1| * Real.exp (|y + l / 2| * |w|) * |C2| * hh d ^ r := by gcongr

end GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay
