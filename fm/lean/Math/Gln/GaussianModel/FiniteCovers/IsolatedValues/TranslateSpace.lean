import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Preliminaries.Translates

noncomputable section
namespace FiniteCoverTheory.Isolation
open Basics Filter GaussianFoundations Matrix

variable {Z : Flow}

theorem exists_coef {R : Rep Z} {ι : ℂˣ →ₜ* Z} (h : R.IsAlgebraic ι) (φ : ℂ →ₗ[ℝ] ℝ) (ne : (fun z => φ (R.tr z)) ≠ 0) :
    ∃ F : Coef Z, F.a = R.a ∧ F.f = (fun z => φ (R.tr z)) ∧ F.IsPolynomial ι := by
  obtain ⟨F, a, f, mem⟩ := exists_of_finite (a := R.a) (finite_translates R φ) ne
    (φ.continuous_of_finiteDimensional.comp (continuous_theta R).matrix_trace)
    (fun t z => by simp only [Rep.tr, theta_mul R (.inr (Cells.real_mem R.H.isOpen t)), theta_real, mul_smul_one, trace_smul, map_smul, smul_eq_mul])
    ⟨R.H, fun x m z => by rw [Rep.tr, theta_mul R (.inr (inv_mem m)), trace_mul_comm, ← theta_mul R (.inl (inv_mem m)), inv_mul_cancel_left]; rfl⟩
  choose A e using mem (((polys R.a).restrictScalars ℝ).comap (.pi fun u => Algebra.linearMap ℝ ℂ ∘ₗ .proj (ι u))) fun x y =>
    part_mem (trace_mem R h x y) φ
  exact ⟨F, a, f, fun h => .of fun i j => A i j h, fun u i j => by rw [a]; exact e i j u⟩

namespace Coef
variable (F : Coef Z)

theorem IsPolynomial.eq_one {F : Coef Z} {ι : ℂˣ →ₜ* Z} (h : F.IsPolynomial ι) (a : F.a = 0) (g u) : F.M (g * ι u * g⁻¹) = 1 := by
  obtain ⟨A, e⟩ := h
  have : F.M (ι u) = F.M (ι 1) := Matrix.ext fun i j => Complex.ofReal_injective (by rw [e, e]; simp [a])
  rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; simp

def Near (n : ℕ) (y z : Z) : Prop := ∀ i j, |F.M y i j - F.M z i j| ≤ (2 ^ (15 * n))⁻¹ ∧ |F.M y⁻¹ i j - F.M z⁻¹ i j| ≤ (2 ^ (15 * n))⁻¹

theorem exists_bound : ∃ K ≥ 0, ∀ z i j, |F.M z i j| ≤ K * Real.exp (F.a * Z.pos z / 2) := by
  obtain ⟨K, h⟩ := Z.isCompact_ker.exists_bound_of_continuousOn (f := fun z i j => F.M z i j) F.continuous.continuousOn
  refine ⟨K, (norm_nonneg _).trans (h 1 Z.pos_one), fun z i j => ?_⟩
  have : |F.M (Z.phase z) i j| ≤ K := (h _ (Z.pos_phase z)).trans' ((norm_le_pi_norm _ i).trans' (norm_le_pi_norm (F.M _ i) j))
  conv_lhs => rw [← Z.real_mul_phase z, map_mul, F.M_real, smul_one_mul, Matrix.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp, mul_comm]
  gcongr

theorem exists_crosses : ∃ C : ℕ, ∀ n ≥ C, ∀ {z θ y y' : Z}, C * F.a * |Z.pos z| ≤ n → C * F.a * |Z.pos (z * θ)| ≤ n → F.Near n y z →
    F.Near n y' (z * θ) → Crosses n (F.form y) (F.dir y') (F.f θ) := by
  obtain ⟨K, K0, hK⟩ := F.exists_bound
  obtain ⟨j, ne⟩ : ∃ j, F.ev j ≠ 0 := Function.ne_iff.1 F.ev_ne
  have T : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n / 32 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  obtain ⟨C, hC⟩ := eventually_atTop.1 (T.eventually_ge_atTop (2 ⊔ (K + 1) ⊔ F.D ⊔ F.D * ‖F.ev‖ ⊔ F.D * ‖F.v‖ ⊔ 2 / |F.ev j|))
  refine ⟨C + 32, fun n hn z θ y y' p p' N N' => ?_⟩
  have big := hC n (by omega)
  have grow {z} (p : (C + 32 : ℕ) * F.a * |Z.pos z| ≤ n) : Real.exp (F.a * Z.pos z / 2) ≤ 2 ^ (n / 32 : ℝ) := by
    grw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp, ← Real.log_two_gt_d9.le, ← p, ← Nat.le_add_left 32 C]
    push_cast; nlinarith [le_abs_self (Z.pos z), abs_nonneg (Z.pos z), F.a.cast_nonneg (α := ℝ)]
  have pow : (2 : ℝ) ^ (n / 8 : ℝ) = (2 ^ (n / 32 : ℝ)) ^ 4 ∧ (2 : ℝ) ^ (4 * n) = (2 ^ (n / 32 : ℝ)) ^ 128 ∧
      ((2 : ℝ) ^ (n / 32 : ℝ)) ^ 134 ≤ 2 ^ (15 * n) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; push_cast
    exact ⟨by ring_nf, by ring_nf, Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [n.cast_nonneg (α := ℝ)])⟩
  generalize (2 : ℝ) ^ (n / 32 : ℝ) = r at big grow pow
  simp only [sup_le_iff, and_assoc] at big
  obtain ⟨two, rK, rD, re, rv, rj⟩ := big
  have one : 1 ≤ r := by linarith
  have row {A : Matrix (Fin F.D) (Fin F.D) ℝ} {s} (h : ∀ i j, |A i j| ≤ s) (i) : |(F.ev ᵥ* A) i| ≤ r * s := by
    have := (abs_nonneg _).trans (h i i)
    exact (abs_dot_le (norm_le_pi_norm F.ev) (h · i)).trans (by grw [← mul_assoc, re])
  have col {A : Matrix (Fin F.D) (Fin F.D) ℝ} {s} (h : ∀ i j, |A i j| ≤ s) (i) : |(A *ᵥ F.v) i| ≤ r * s := by
    have := (abs_nonneg _).trans (h i i)
    exact (abs_dot_le (h i) (norm_le_pi_norm F.v)).trans (by grw [mul_comm s, ← mul_assoc, rv])
  have size {y z} (p : (C + 32 : ℕ) * F.a * |Z.pos z| ≤ n) (N : F.Near n y z) (i j) : |F.M y i j| ≤ r ^ 2 := by
    have := sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans (N i j).1)
    grw [this, hK, grow p, ← one_le_pow₀ one_le_two]; nlinarith
  have inv {y} (N : F.Near n y z) := size (y := y⁻¹) (z := z⁻¹) (by simpa using p) fun i j => by simpa using (N i j).symm
  have cube : r * r ^ 2 ≤ r ^ 4 := by rw [← pow_succ']; exact pow_le_pow_right₀ one (by norm_num)
  refine ⟨by omega, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Real.rpow_neg zero_le_two, pow.1, pow.2.1]
  · exact rD.trans (le_self_pow₀ one (by norm_num))
  · exact fun i => (row (inv N) i).trans cube
  · by_contra! h
    have : |(F.form y ᵥ* F.M y) j| ≤ _ := abs_dot_le (fun i => (h i).le) (size p N · j)
    rw [form, vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, vecMul_one] at this
    grw [div_le_iff₀ (abs_pos.2 ne), this, rD] at rj
    field_simp at rj; norm_num at rj
  · exact fun i => (col (size p' N') i).trans cube
  · have a := abs_dot_le (row (A := F.M y⁻¹ - F.M z⁻¹) fun i j => (N i j).2) (col (size p' N'))
    have b := abs_dot_le (row (inv (y := z) (by simp [Near]))) (col (A := F.M y' - F.M (z * θ)) fun i j => (N' i j).1)
    rw [vecMul_sub, sub_dotProduct] at a
    rw [sub_mulVec, dotProduct_sub] at b
    rw [← F.form_dir z]
    refine (abs_sub_le ..).trans ((add_le_add a b).trans ?_)
    grw [rD, ← pow.2.2]; field_simp; linarith

end Coef
end FiniteCoverTheory.Isolation
