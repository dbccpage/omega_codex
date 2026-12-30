import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Local
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.BlockReversal

open Matrix Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPolynomialGrowth₂
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.LocalOrderOfZero GeneralLinearForms.Proofs₂.RankinSelbergBlockReversal
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem Bn_bn_and_one_le_bn (y : GL (Fin n) 𝕜) : HasEntriesBoundedBy (bn y) y ∧ 1 ≤ bn y := by
  have nn : 0 ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  refine ⟨fun a b => ?_, by unfold bn; linarith⟩
  have t : ‖y.val a b‖ + ‖y.inv a b‖ ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ + ‖y.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖y.val a b‖ + ‖y.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
  unfold bn
  constructor <;> nlinarith [norm_nonneg (y.val a b), norm_nonneg (y.inv a b)]

theorem bound_transpose_inv {g : GL (Fin n) 𝕜} {C : ℝ} (h : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C (transposeInverse₃ g) := fun a b => ⟨(h b a).2, (h b a).1⟩

theorem continuous_transpose_inv : Continuous (transposeInverse₃ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun g : GL (Fin n) 𝕜 => (g.inv)ᵀ
    exact (Units.continuous_val.comp continuous_inv : Continuous fun g : GL (Fin n) 𝕜 => (g⁻¹).val).matrix_transpose
  · show Continuous fun g : GL (Fin n) 𝕜 => (g.val)ᵀ
    exact (Units.continuous_val : Continuous fun g : GL (Fin n) 𝕜 => g.val).matrix_transpose

theorem whittakerType_polynomial_growth {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ (x : GL (Fin n) 𝕜) (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D x → ‖W x‖ ≤ C * D ^ q := by
  obtain ⟨_, _, r, B, M, h3⟩ := h
  refine ⟨|B 0|, M 0, abs_nonneg _, fun x D hD hx => ?_⟩
  have h4 := h3 x D hD hx 0 1 (fun _ => 1) 1 (by intro a b _; rw [Units.val_one, one_apply]) (by show (1 : GL (Fin n) 𝕜).val * _ = 1; simp)
  have e1 : (dg (fun _ : Fin n => (1 : 𝕜ˣ)) : GL (Fin n) 𝕜) = 1 := by
    apply Units.ext; ext a b; simp [dg, one_apply, diagonal_apply]
  have e2 : hgt (fun _ : Fin n => (1 : 𝕜ˣ)) = 1 := by simp [hgt]
  simp only [pow_zero, ite_self, Finset.prod_const_one, mul_one, e1, one_mul, e2, one_pow] at h4
  calc ‖W x‖ ≤ B 0 * D ^ M 0 := h4
    _ ≤ |B 0| * D ^ M 0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem main : InverseTransposeBlockMatrixIdentity → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → AuxiliaryWhittakerModerateGrowth := by
  intro hbM hwl 𝕜 _ N r hr W y₀ hW
  obtain ⟨_, _, hww, huni, _⟩ := hwl 𝕜 (N + 1)
  set P : GL (Fin (N + 1)) 𝕜 := pw 𝕜 N r with hP
  have tP : transposeInverse₃ P = P := by rw [hP]; unfold pw; rw [invTranspose_mul₁₁, tinv_wl_eq_wl, transposeInv_pow, transpose_inv_cyclic_shift]
  have cA : ∀ A B : GL (Fin (N + 1)) 𝕜, Continuous fun g : GL (Fin (N + 1)) 𝕜 => A * transposeInverse₃ g * B := fun A B =>
    (continuous_const.mul continuous_transpose_inv).mul continuous_const
  have bA : ∀ A B : GL (Fin (N + 1)) 𝕜, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ g, HasEntriesBoundedBy (C₀ * bn g) (A * transposeInverse₃ g * B) := by
    intro A B
    have a1 := Bn_bn_and_one_le_bn A; have b1 := Bn_bn_and_one_le_bn B
    refine ⟨(((N + 1 : ℕ) : ℝ) + 1) * ((((N + 1 : ℕ) : ℝ) + 1) * bn A) * bn B, ?_, fun g => ?_⟩
    · have p : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (N + 1); linarith
      have p2 : 1 ≤ (((N + 1 : ℕ) : ℝ) + 1) * bn A := one_le_mul_of_one_le_of_one_le p a1.2
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p p2) b1.2
    · have g1 := Bn_bn_and_one_le_bn g
      have s1 := entryBound_mul₉ a1.1 (bound_transpose_inv g1.1) (by linarith [a1.2]) (by linarith [g1.2])
      have s2 := entryBound_mul₉ s1 b1.1 (by have := a1.2; have := g1.2; positivity) (by linarith [b1.2])
      have e : (((N + 1 : ℕ) : ℝ) + 1) * ((((N + 1 : ℕ) : ℝ) + 1) * bn A * bn g) * bn B = (((N + 1 : ℕ) : ℝ) + 1) * ((((N + 1 : ℕ) : ℝ) + 1) * bn A) * bn B * bn g := by ring
      rw [e] at s2; exact s2
  have eV : ∀ g, TransposeInverseTranslate r W y₀ g = W (wl (N + 1) * transposeInverse₃ g * (P * y₀)) := fun g => by unfold TransposeInverseTranslate; rw [← hP, mul_assoc]
  have eY : ∀ g, yg r y₀ g = P⁻¹ * transposeInverse₃ g * (P * y₀) := fun g => by unfold yg; rw [← hP, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show TransposeInverseTranslate r W y₀ = fun g => W (wl (N + 1) * transposeInverse₃ g * (P * y₀)) from funext eV]; exact hW.1.comp (cA _ _)
  · intro u x hu
    rw [eV, eV, invTranspose_mul₁₁]
    have e : wl (N + 1) * (transposeInverse₃ u * transposeInverse₃ x) * (P * y₀) = (wl (N + 1) * transposeInverse₃ u * wl (N + 1)) * (wl (N + 1) * transposeInverse₃ x * (P * y₀)) := by
      have : wl (N + 1) * transposeInverse₃ u * wl (N + 1) * (wl (N + 1) * transposeInverse₃ x * (P * y₀)) = wl (N + 1) * transposeInverse₃ u * (wl (N + 1) * wl (N + 1)) * transposeInverse₃ x * (P * y₀) := by group
      rw [this, hww]; group
    rw [e, hW.2.1 _ _ (huni u hu).1, (huni u hu).2]
    congr 2
    push_cast; ring
  · obtain ⟨C, q, hC, hg⟩ := whittakerType_polynomial_growth hW
    obtain ⟨C₀, h1, h2⟩ := bA (wl (N + 1)) (P * y₀)
    refine ⟨C * C₀ ^ q, q, fun x => ?_⟩
    rw [eV]
    have := hg _ _ (one_le_mul_of_one_le_of_one_le h1 (Bn_bn_and_one_le_bn x).2) (h2 x)
    calc _ ≤ C * (C₀ * bn x) ^ q := this
      _ = C * C₀ ^ q * bn x ^ q := by rw [mul_pow]; ring
  · rw [show yg r y₀ = fun g => P⁻¹ * transposeInverse₃ g * (P * y₀) from funext eY]; exact cA _ _
  · obtain ⟨C₀, h1, h2⟩ := bA P⁻¹ (P * y₀)
    exact ⟨C₀, h1, fun g => by rw [eY]; exact h2 g⟩
  · intro x Y g
    have hb := hbM 𝕜 N r hr x Y
    have hb2 := congrArg transposeInverse₃ hb
    rw [invTranspose_mul₁₁, tinv_wl_eq_wl, invTranspose_invTranspose₉, invTranspose_mul₁₁] at hb2
    have hb3 : wl (N + 1) * (sg (N + 1) ^ r * hY x Y) = transposeInverse₃ (up N.le_succ (lw x Y)) * P := by
      rw [hb2]; congr 1
    have hb4 : wl (N + 1) * transposeInverse₃ (up N.le_succ (lw x Y)) = sg (N + 1) ^ r * hY x Y * P⁻¹ := by
      have : transposeInverse₃ (up N.le_succ (lw x Y)) = wl (N + 1) * (sg (N + 1) ^ r * hY x Y) * P⁻¹ := by rw [hb3]; group
      rw [this, ← mul_assoc, ← mul_assoc, ← mul_assoc, hww, one_mul]
    rw [eV, eY, invTranspose_mul₁₁]
    have e9 : wl (N + 1) * (transposeInverse₃ (up N.le_succ (lw x Y)) * transposeInverse₃ g) * (P * y₀) = (wl (N + 1) * transposeInverse₃ (up N.le_succ (lw x Y))) * transposeInverse₃ g * (P * y₀) := by group
    rw [e9, hb4]
    congr 1; group

end GeneralLinearForms.Proofs₂.RankinSelbergPolynomialGrowth₂
