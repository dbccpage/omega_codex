import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.BlockMeasurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem ent_le' {n l : ℕ} (x : Fin n → Fin l → K) (a : Fin n) (b : Fin l) : ‖x a b‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)

theorem sz_ge {n : ℕ} (g : GL (Fin n) K) (a b : Fin n) : ‖g.val a b‖ ≤ sz g ∧ ‖g.inv a b‖ ≤ sz g := by
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    have := Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
    exact this.trans (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
  unfold sz
  constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]

theorem bn_sz_of_generalLinearGroup {n : ℕ} (g : GL (Fin n) K) : HasEntriesBoundedBy (sz g) g := fun a b => sz_ge g a b

theorem one_le_sz' {n : ℕ} (g : GL (Fin n) K) : 1 ≤ sz g := by
  unfold sz
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem bn_mul_succ_mul {n : ℕ} (x y : GL (Fin n) K) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hx : HasEntriesBoundedBy C x) (hy : HasEntriesBoundedBy D y) :
    HasEntriesBoundedBy ((n + 1) * C * D) (x * y) := by
  intro a b
  constructor
  · show ‖(x.val * y.val) a b‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c, ‖x.val a c * y.val c b‖ ≤ ∑ c : Fin n, C * D := Finset.sum_le_sum fun c _ => by
          rw [norm_mul]; exact mul_le_mul (hx a c).1 (hy c b).1 (norm_nonneg _) hC
      _ = n * (C * D) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg hC hD]
  · show ‖(y.inv * x.inv) a b‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c, ‖y.inv a c * x.inv c b‖ ≤ ∑ c : Fin n, D * C := Finset.sum_le_sum fun c _ => by
          rw [norm_mul]; exact mul_le_mul (hy a c).2 (hx c b).2 (norm_nonneg _) hD
      _ = n * (C * D) := by simp [mul_comm]
      _ ≤ _ := by nlinarith [mul_nonneg hC hD]

theorem norm_mul_le_of_Bn_one {n : ℕ} (y : Mx n K) (κ : GL (Fin n) K) (hκ : HasEntriesBoundedBy 1 κ) :
    ‖(of.symm (of y * κ.val) : Mx n K)‖ ≤ n * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  show ‖(of y * κ.val) a b‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖of y a c * κ.val c b‖ ≤ ∑ c : Fin n, ‖y‖ := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hκ c b).1).trans (ent_le' y a c)
    _ = n * ‖y‖ := by simp

def RapidDecayMajorant {n : ℕ} (Cf : ℕ → ℝ) (m : ℝ) (x : Mx n K) : ℂ := ((⨅ N : ℕ, Cf N * m ^ N / (1 + ‖x‖) ^ N : ℝ) : ℂ)

variable {n : ℕ} {Cf : ℕ → ℝ} {m : ℝ}

theorem pt_nonneg (hC : ∀ N, 0 ≤ Cf N) (hm : 0 ≤ m) (x : Mx n K) : 0 ≤ ⨅ N : ℕ, Cf N * m ^ N / (1 + ‖x‖) ^ N :=
  le_ciInf fun N => by have := hC N; positivity

theorem pt_bdd (hC : ∀ N, 0 ≤ Cf N) (hm : 0 ≤ m) (x : Mx n K) :
    BddBelow (Set.range fun N : ℕ => Cf N * m ^ N / (1 + ‖x‖) ^ N) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; have := hC N; positivity⟩

theorem pt_dec (hC : ∀ N, 0 ≤ Cf N) (hm : 0 ≤ m) (N : ℕ) (x : Mx n K) : ‖RapidDecayMajorant Cf m x‖ * (1 + ‖x‖) ^ N ≤ Cf N * m ^ N := by
  rw [RapidDecayMajorant, Complex.norm_real, Real.norm_of_nonneg (pt_nonneg hC hm x)]
  have h := ciInf_le (pt_bdd hC hm x) N
  have hp : 0 < (1 + ‖x‖) ^ N := by positivity
  calc _ ≤ Cf N * m ^ N / (1 + ‖x‖) ^ N * (1 + ‖x‖) ^ N := mul_le_mul_of_nonneg_right h hp.le
    _ = _ := div_mul_cancel₀ _ hp.ne'

theorem pt_ge (Ψ : Mx n K → ℂ) (hC : ∀ N x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ Cf N) (hC0 : ∀ N, 0 ≤ Cf N) (hm : 1 ≤ m)
    (y x : Mx n K) (hxy : 1 + ‖x‖ ≤ m * (1 + ‖y‖)) : ‖Ψ y‖ ≤ ‖RapidDecayMajorant Cf m x‖ := by
  rw [RapidDecayMajorant, Complex.norm_real, Real.norm_of_nonneg (pt_nonneg hC0 (by linarith) x)]
  refine le_ciInf fun N => ?_
  have h2 : 0 < 1 + ‖x‖ := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc ‖Ψ y‖ * (1 + ‖x‖) ^ N ≤ ‖Ψ y‖ * (m * (1 + ‖y‖)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2.le hxy N) (norm_nonneg _)
    _ = (‖Ψ y‖ * (1 + ‖y‖) ^ N) * m ^ N := by rw [mul_pow]; ring
    _ ≤ Cf N * m ^ N := mul_le_mul_of_nonneg_right (hC N y) (by positivity)

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem pt_meas : Measurable (RapidDecayMajorant (n := n) (K := K) Cf m) := by
  apply Complex.measurable_ofReal.comp
  refine Measurable.iInf fun N => ?_
  exact (Continuous.div continuous_const ((continuous_const.add continuous_norm).pow N) fun x => (pow_pos (by positivity : (0:ℝ) < 1 + ‖x‖) N).ne').measurable

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
