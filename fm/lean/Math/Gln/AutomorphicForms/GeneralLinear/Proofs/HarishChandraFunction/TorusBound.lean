import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.CompactGroupIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.InterpolationInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
variable {D : GL (Fin n) K → ℝ} {ν : Measure (GL (Fin n) K)}

def X (d : ℕ) (D : GL (Fin n) K → ℝ) (ν : Measure (GL (Fin n) K)) (g : GL (Fin n) K) : ℝ≥0∞ := ∫⁻ κ, ENNReal.ofReal (D (κ * g) ^ (d : ℝ)) ∂ν

theorem dec (L : LF μ d Kp) (g : GL (Fin n) K) : ∃ y t κ, Uni y ∧ κ ∈ Kp n ∧ g = y * dg t * κ := by
  obtain ⟨C, hC⟩ := BruhatCellMinorBound.exists_bn g
  obtain ⟨y, t, κ, h1, h2, h3, -⟩ := L.iw n g C hC
  exact ⟨y, t, κ, h1, h2, h3⟩

omit [MeasurableSpace K] [BorelSpace K] [ProperSpace K] in
theorem measurable_ofReal_rpow_of_isD {J} (hD : IsIwasawaHalfModulus J D) : Measurable fun g => ENNReal.ofReal (D g ^ (d : ℝ)) :=
  ENNReal.measurable_ofReal.comp (hD.1.measurable.pow_const _)

omit [MeasurableSpace K] [BorelSpace K] in
theorem X_meas {J} (hD : IsIwasawaHalfModulus J D) (hν : IsHaarProbabilityOn J ν) : Measurable (X d D ν) := by
  have := hν.prob
  exact Measurable.lintegral_prod_left (f := fun κ g => ENNReal.ofReal (D (κ * g) ^ (d : ℝ))) ((measurable_ofReal_rpow_of_isD hD).comp measurable_mul)

omit [MeasurableSpace K] [BorelSpace K] in
theorem X_left {J} (hD : IsIwasawaHalfModulus J D) (hν : IsHaarProbabilityOn J ν) (g κ : GL (Fin n) K) (hκ : κ ∈ J) : X d D ν (κ * g) = X d D ν g := by
  unfold X
  conv_rhs => rw [← (hν.inv κ hκ).2]
  rw [lintegral_map (f := fun x => ENNReal.ofReal (D (x * g) ^ (d : ℝ))) ((measurable_ofReal_rpow_of_isD hD).comp (measurable_mul_const g)) (measurable_mul_const κ)]
  simp only [mul_assoc]

theorem X_right (hm : MatApi K n) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp n) D) (g κ : GL (Fin n) K) (hκ : κ ∈ Kp n) : X d D ν (g * κ) = X d D ν g := by
  unfold X
  simp only [← mul_assoc, (ModulusCharacterTriangular.rules hm _ (dec L) D hD _).2.1 κ hκ]

theorem D1 (hm : MatApi K n) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp n) D) (t : Fin n → Kˣ) : ∃ P ∈ Kp n, ∀ κ ∈ Kp n,
    D (κ * dg t) * bt (κ * P) ≤ (∏ i : Fin n, (i.val.factorial : ℝ)) * √(E t) := by
  obtain ⟨σ, hσ⟩ := E_sort t
  set ρ := σ * Fin.revPerm with hρ
  have hP : (PermutationMatrices.pg ρ⁻¹ : GL (Fin n) K) ∈ Kp n := L.perm n ρ⁻¹ _ rfl
  refine ⟨_, hP, fun κ hκ => ?_⟩
  have e1 : dg t * PermutationMatrices.pg ρ⁻¹ = PermutationMatrices.pg ρ⁻¹ * dg (t ∘ ρ) := by
    rw [PermutationMatrices.pg_mul_dg]; congr 2; funext i; simp
  have e2 : κ * dg t * PermutationMatrices.pg ρ⁻¹ = κ * PermutationMatrices.pg ρ⁻¹ * (1 * dg (t ∘ ρ)) := by rw [mul_assoc, e1, one_mul, mul_assoc]
  have e3 := BruhatCellMinorBound.bt_mul_uni_dg_right (κ * PermutationMatrices.pg ρ⁻¹) 1 (t ∘ ρ) PermutationMatrices.uni_one
  have e4 : dh (t ∘ ρ) * √(E t) = 1 := by rw [← hσ]; exact ModulusCharacterReversal.dh_comp_rev_mul_self (t ∘ σ)
  have e5 : ‖(κ * PermutationMatrices.pg ρ⁻¹ * (1 * dg (t ∘ ρ))).val.det‖ = ‖(dg (t ∘ ρ)).val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, ((L.cpt n).2 _ (mul_mem hκ hP)).2, one_mul, one_mul]
  obtain ⟨y, s, κ', hy, hκ', hg⟩ := dec L (κ * PermutationMatrices.pg ρ⁻¹ * (1 * dg (t ∘ ρ)))
  have e6 := BruhatCellMinorBound.bound _ D hD y κ' s hy hκ' ((L.cpt n).2 _ hκ').1 ((L.cpt n).2 _ hκ').2 fun i => Fin.castLE i.2.le
  rw [← hg, e5] at e6
  change _ * bt _ ≤ _ at e6
  rw [e3, ← e2, (ModulusCharacterTriangular.rules hm _ (dec L) D hD _).2.1 _ hP, ← mul_assoc] at e6
  have hp : 0 < ‖(dg (t ∘ ρ)).val.det‖ ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (norm_pos_iff.2 (det_ne _)) _
  have e7 := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right e6 hp) (Real.sqrt_nonneg (E t))
  rw [mul_assoc, mul_assoc, e4, mul_one] at e7
  exact e7

theorem D2 {n : ℕ} {D : GL (Fin (n + 1)) K → ℝ} (hm : MatApi K (n + 1)) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp (n + 1)) D) (t : Fin (n + 1) → Kˣ) (κ) (hκ : κ ∈ Kp (n + 1)) :
    D (κ * dg t) ≤ (((n + 1 : ℕ) : ℝ) / √(E t) ^ 2) ^ ((n + 1) * (n + 1)) := by
  have e1 : κ * dg t = 1 * dg (fun _ => t 0) * (κ * dg fun i => t i * (t 0)⁻¹) := by
    rw [one_mul, ← mul_assoc, ← mul_diagonal_const_comm, mul_assoc, ← hm.dg.1]
    congr 2; funext i; simp [mul_comm]
  have hB : HasEntriesBoundedBy (E t)⁻¹ (κ * dg fun i => t i * (t 0)⁻¹) := by
    intro a b
    have h1 := ((L.cpt _).2 κ hκ).1 a b
    constructor
    · rw [Units.val_mul, ModulusCharacterTriangular.diagonalUnit_val₉, mul_diagonal, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) h1.1).trans ?_
      rw [le_inv_comm₀ (norm_pos_iff.2 (Units.ne_zero _)) (E_pos t)]
      simpa [div_eq_mul_inv, mul_comm] using E_le t 0 b
    · show ‖((κ * dg fun i => t i * (t 0)⁻¹)⁻¹).val a b‖ ≤ _
      rw [_root_.mul_inv_rev, Units.val_mul, ModulusCharacterTriangular.diagonalUnit_inv_val₃, diagonal_mul, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) h1.2).trans ?_
      rw [le_inv_comm₀ (norm_pos_iff.2 (Units.ne_zero _)) (E_pos t)]
      simpa [div_eq_mul_inv, mul_comm] using E_le t a 0
  obtain ⟨y, s, κ', hy, hκ', hg, hs⟩ := L.iw _ _ _ hB
  rw [e1, (ModulusCharacterTriangular.rules hm _ (dec L) D hD _).2.2 _ _ PermutationMatrices.uni_one, dh_const_eq_one, one_mul, hg, hD.2 y s κ' hκ' hy, Real.sq_sqrt (E_pos t).le]
  exact dh_le_pow_of_max_le s _ hs

theorem X_tor {n : ℕ} {D : GL (Fin (n + 1)) K → ℝ} {ν} (hmat : ReductionTheory.St_mat) (hnu : St_nu) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp (n + 1)) D) (hν : IsHaarProbabilityOn (Kp (n + 1)) ν)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, X d D ν (dg t) ≤ ENNReal.ofReal (C * √(E t) ^ (d * θ)) := by
  set N := (n + 1) * (n + 1) with hN
  have N0 : (0 : ℝ) < N := by positivity
  have d0 : (0 : ℝ) < d := by exact_mod_cast L.pos
  set l := (θ + 2 * N) / (1 + 2 * N) with hl
  have l0 : 0 < l := by positivity
  have l1 : l < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have l2 : l - 2 * N * (1 - l) = θ := by rw [hl]; field_simp; ring
  have hI := gk hmat hnu L (n + 1) ν (l * d) hν (by positivity) (by nlinarith)
  set C0 := ∏ i : Fin (n + 1), (i.val.factorial : ℝ) with hC0
  have C1 : 0 < C0 := Finset.prod_pos fun i _ => by positivity
  set A := C0 ^ (l * d) * ((n + 1 : ℕ) : ℝ) ^ (N * (1 - l) * d) with hA
  have A0 : 0 < A := by positivity
  refine ⟨A * (∫⁻ κ, GindikinKarpelevichIntegral.ff (l * d) κ ∂ν).toReal, by positivity, fun t => ?_⟩
  obtain ⟨P, hP, h⟩ := D1 (hmat K _) L hD t
  have u0 := Real.sqrt_pos.2 (E_pos t)
  have hf := GindikinKarpelevichIntegral.measurable_averagingIntegrand (K := K) (n := n + 1) BruhatCellMinorBound.continuous_bt₂ (l * d)
  have e1 : ∫⁻ κ, GindikinKarpelevichIntegral.ff (l * d) (κ * P) ∂ν = ∫⁻ κ, GindikinKarpelevichIntegral.ff (l * d) κ ∂ν := by
    conv_rhs => rw [← (hν.inv P hP).2]
    rw [lintegral_map hf (measurable_mul_const P)]
  calc X d D ν (dg t) ≤ ∫⁻ κ, ENNReal.ofReal (A * √(E t) ^ (d * θ)) * GindikinKarpelevichIntegral.ff (l * d) (κ * P) ∂ν := by
        refine lintegral_mono_ae (hν.ae.mono fun κ hκ => ?_)
        unfold GindikinKarpelevichIntegral.ff
        have b0 : 0 ≤ bt (κ * P) := Finset.prod_nonneg fun _ _ => norm_nonneg _
        rcases b0.eq_or_lt with b1 | b1
        · rw [← b1, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by nlinarith), ENNReal.mul_top (by simp; positivity)]
          exact le_top
        · rw [ENNReal.ofReal_rpow_of_pos b1, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mix (ModulusCharacterTriangular.rules (hmat K _) _ (dec L) D hD _).1 b1 C1 u0 (by positivity) d0.le l0.le l1.le
            (h κ hκ) (D2 (hmat K _) L hD t κ hκ) l2)
    _ = _ := by
        rw [lintegral_const_mul (f := fun κ => GindikinKarpelevichIntegral.ff (l * d) (κ * P)) _ (hf.comp (measurable_mul_const P)), e1, mul_right_comm A,
          ENNReal.ofReal_mul (p := A * _) (by positivity), ENNReal.ofReal_toReal hI.ne]

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
