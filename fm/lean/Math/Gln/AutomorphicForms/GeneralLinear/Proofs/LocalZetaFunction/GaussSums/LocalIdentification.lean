import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.SupportScaledUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem int_tr {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] {n : ℕ} (m : Mx n K) (H : Mx n K → ℂ) :
    ∫ x, H (x + m) ∂muM μ n n = ∫ x, H x ∂muM μ n n := by
  unfold muM
  have i1 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  have i2 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  simp only [add_comm _ m]
  exact integral_add_left_eq_self H m

theorem scalarBlock_one_mul {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal 1 (a * b) : GL (Fin 1) R) = blockScalarDiagonal 1 a * blockScalarDiagonal 1 b := by
  apply Units.ext
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst hij
  simp [blockScalarDiagonal]

theorem diagOne_one {R : Type} [CommRing R] : (blockScalarDiagonal 1 (1 : Rˣ) : GL (Fin 1) R) = 1 := by
  apply Units.ext
  ext i j
  simp [blockScalarDiagonal, Matrix.one_apply, Matrix.diagonal_apply]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem exists_norm_eq_residueCard_zpow (B : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (hx : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ (-j) := by
  have a3 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.log (Valued.v x)), ((B.nrm v x).2.1 _).1 ?_⟩
  rw [neg_neg, WithZero.exp_log a3]

theorem localCharacter_map_mul (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (a b : (l.adicCompletion k)ˣ) : cu χ l (a * b) = cu χ l a * cu χ l b := by
  simp only [cu, scalarBlock_one_mul, map_mul]

theorem localCharacter_map_one (χ : (Ad k)ˣ →* ℂ) (l : Pl k) : cu χ l 1 = 1 := by
  simp only [cu, diagOne_one, map_one]

def LocalCharacterExtendZero (χ : (Ad k)ˣ →* ℂ) (v : Pl k) : v.adicCompletion k →* ℂ where
  toFun a := if h : a = 0 then 0 else cu χ v (Units.mk0 a h)
  map_one' := by
    rw [dif_neg one_ne_zero]
    have : Units.mk0 (1 : v.adicCompletion k) one_ne_zero = 1 := Units.ext rfl
    rw [this, localCharacter_map_one]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb), ← localCharacter_map_mul]
    congr 1
    exact Units.ext rfl

theorem Xi_unit (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (x : (v.adicCompletion k)ˣ) : LocalCharacterExtendZero χ v x.val = cu χ v x := by
  change (if h : x.val = 0 then 0 else cu χ v (Units.mk0 x.val h)) = _
  rw [dif_neg x.ne_zero]
  congr 1
  exact Units.ext rfl

theorem mem_maximalCompact_iff_isIntegralUnimodular (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) : κ ∈ KO v n ↔ IsIntegralUnimodular κ.val := by
  have hU : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((hb.nrm v x).2.2 y).2
  constructor
  · intro h
    have h1 := (hc.ko v κ).1 h
    refine ⟨fun a b => (h1 a b).1, ?_⟩
    have d1 := det_int hU κ.val fun a b => (h1 a b).1
    have d2 := det_int hU κ.inv fun a b => (h1 a b).2
    have d3 : ‖κ.val.det‖ * ‖κ.inv.det‖ = 1 := by rw [← norm_mul, ← det_mul, κ.val_inv, det_one, norm_one]
    refine le_antisymm d1 ?_
    calc (1 : ℝ) = ‖κ.val.det‖ * ‖κ.inv.det‖ := d3.symm
      _ ≤ ‖κ.val.det‖ * 1 := mul_le_mul_of_nonneg_left d2 (norm_nonneg _)
      _ = _ := mul_one _
  · intro h
    refine (hc.ko v κ).2 fun a b => ⟨h.1 a b, ?_⟩
    have e : κ.inv = κ.val⁻¹ := Matrix.coe_units_inv κ
    rw [e]
    exact (InM_inv_of_InM hU h).1 a b

theorem truncatedCharacter_one_eq (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (χ : (Ad k)ˣ →* ℂ) (v : Pl k) : (DetCharacterTestFunction χ v 1 : Mx n _ → ℂ) = T (LocalCharacterExtendZero χ v) := by
  have hU : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((hb.nrm v x).2.2 y).2
  funext x
  unfold DetCharacterTestFunction T
  by_cases h : IsUnit (of x)
  · rw [dif_pos h]
    have hk : h.unit ∈ PrincipalCongruenceSubgroup₉ v n 1 ↔ IsIntegralUnimodular (of x) := by
      constructor
      · intro m; exact (mem_maximalCompact_iff_isIntegralUnimodular hb hc v h.unit).1 m.1
      · intro m
        refine ⟨(mem_maximalCompact_iff_isIntegralUnimodular hb hc v h.unit).2 m, fun a b => ?_⟩
        rw [norm_one, Matrix.sub_apply, sub_eq_add_neg]
        refine (hU _ _).trans (max_le (m.1 a b) ?_)
        rw [norm_neg]
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.one_apply_ne hab]
    by_cases m : IsIntegralUnimodular (of x)
    · rw [if_pos (hk.2 m), if_pos m, ← Xi_unit]
      rfl
    · rw [if_neg (fun m' => m (hk.1 m')), if_neg m]
  · rw [dif_neg h, if_neg]
    intro m
    exact h ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_ne_zero_of_InM m)))

theorem fourier_truncatedCharacter_one_eq (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (μ : Measure (v.adicCompletion k)) (y : Mx n (v.adicCompletion k)) :
    LocalMatrixFourierTransform₂ v μ (DetCharacterTestFunction χ v 1) y = F μ (LocalCharacterExtendZero χ v) (fun x => psi (ev v x)) y := by
  rw [truncatedCharacter_one_eq hb hc]; rfl

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
