import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def rho (g : GL (Fin n) 𝕜) : ℝ := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)

theorem one_le_rho (g : GL (Fin n) 𝕜) : 1 ≤ rho g := by
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by positivity
  unfold rho; linarith

theorem entryBound_rho_self (g : GL (Fin n) 𝕜) : HasEntriesBoundedBy (rho g) g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun i _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun i _ => by positivity) (Finset.mem_univ a)
  have := norm_nonneg (g.val a b)
  have := norm_nonneg (g.inv a b)
  unfold rho
  constructor <;> linarith

theorem ent_mul (A B : Matrix (Fin n) (Fin n) 𝕜) (C D : ℝ) (hC : 0 ≤ C) (hA : ∀ a b, ‖A a b‖ ≤ C) (hB : ∀ a b, ‖B a b‖ ≤ D) (a b : Fin n) :
    ‖(A * B) a b‖ ≤ (n + 1) * C * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hB a b)
  rw [Matrix.mul_apply]
  calc ‖∑ k, A a k * B k b‖ ≤ ∑ k : Fin n, C * D := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]; exact mul_le_mul (hA a k) (hB k b) (norm_nonneg _) hC
    _ = n * (C * D) := by simp
    _ ≤ (n + 1) * C * D := by nlinarith [mul_nonneg hC hD]

theorem entryBound_mul₃ (x y : GL (Fin n) 𝕜) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hx : HasEntriesBoundedBy C x) (hy : HasEntriesBoundedBy D y) : HasEntriesBoundedBy ((n + 1) * C * D) (x * y) := by
  intro a b
  refine ⟨ent_mul x.val y.val C D hC (fun a b => (hx a b).1) (fun a b => (hy a b).1) a b, ?_⟩
  have := ent_mul y.inv x.inv D C hD (fun a b => (hy a b).2) (fun a b => (hx a b).2) a b
  have e : ((n : ℝ) + 1) * C * D = (n + 1) * D * C := by ring
  rw [e]; exact this

theorem wt_tr (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (h : IsWhittakerTypeWithGauges c W) : IsWhittakerTypeWithGauges c (fun x => W (x * g)) := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨h1.comp (continuous_id.mul continuous_const), fun y x hy => ?_, r, fun N => B N * ((n + 1) * rho g) ^ M N, M, fun g' C hC hg' => ?_⟩
  · simp only; rw [mul_assoc, h2 y _ hy]
  · have hr := one_le_rho g
    have hb := entryBound_mul₃ g' g C (rho g) (by linarith) (by linarith) hg' (entryBound_rho_self g)
    have h1' : (1 : ℝ) ≤ (n + 1) * C * rho g := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ (n + 1) * C * rho g := by gcongr
    have := h3 (g' * g) _ h1' hb
    have e1 : (fun x => W (x * (g' * g))) = fun x => (fun x => W (x * g)) (x * g') := by funext x; simp only [mul_assoc]
    have e2 : (fun N => B N * ((n + 1) * C * rho g) ^ M N) = fun N => B N * ((n + 1) * rho g) ^ M N * C ^ M N := by
      funext N; rw [mul_assoc (B N), ← mul_pow]; congr 2; ring
    rw [e1, e2] at this
    exact this

theorem growth_condition_of_whittaker_type (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (h : IsWhittakerTypeWithGauges c W) : LG (MonoidHom.id _) W := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨M 0, fun g => ⟨h1.comp (continuous_const.mul continuous_id), B 0 * ((n + 1) * rho g) ^ M 0, fun x C hC hx => ?_⟩⟩
  have hr := one_le_rho g
  have hb := entryBound_mul₃ g x (rho g) C (by linarith) (by linarith) (entryBound_rho_self g) hx
  have h1' : (1 : ℝ) ≤ (n + 1) * rho g * C := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (n + 1) * rho g * C := by gcongr
  have := h3 (g * x) _ h1' hb 0 1 1 1 (fun a b _ => by simp [Matrix.one_apply]) (by simp [IsUnitaryGL])
  have d1 : dg (1 : Fin n → 𝕜ˣ) = 1 := Units.ext (by simp [dg])
  have d2 : hgt (1 : Fin n → 𝕜ˣ) = 1 := by simp [hgt]
  simp only [d1, d2, one_mul, pow_zero, ite_self, Finset.prod_const_one, mul_one, one_pow] at this
  simp only [MonoidHom.id_apply]
  rw [mul_assoc, ← mul_pow]; exact this

theorem glIntegral_const_mul₂ [MeasurableSpace 𝕜] (μ : Measure 𝕜) (z : ℂ) (F : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun t => z * F t) = z * GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1; funext t
  unfold ex0
  split_ifs
  · ring
  · simp

theorem modulus_mul_eq₂ (x y : 𝕜) : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]
theorem modulus_inv_eq (x : 𝕜) : md x⁻¹ = (md x)⁻¹ := by unfold md; rw [norm_inv, inv_pow]
theorem md_pos (t : 𝕜ˣ) : 0 < md t.val := by unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _
theorem detUnit_mul₃ (x y : GL (Fin n) 𝕜) : dt (x * y) = dt x * dt y := map_mul _ x y
theorem detUnit_val₃ (x : GL (Fin n) 𝕜) : (dt x).val = x.val.det := rfl

end GeneralLinearForms.Proofs₂.WhittakerTranslation
