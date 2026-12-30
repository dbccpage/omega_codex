import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

lemma sum_mul_le (x y : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, ‖(x * y) a b‖ ≤ (∑ a, ∑ b, ‖x a b‖) * ∑ a, ∑ b, ‖y a b‖ := by
  have h1 : ∀ a b, ‖(x * y) a b‖ ≤ ∑ c, ‖x a c‖ * ‖y c b‖ := fun a b => by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_mul _ _).le)
  have h2 : ∀ a c, ‖x a c‖ * ∑ b, ‖y c b‖ ≤ ‖x a c‖ * ∑ c', ∑ b, ‖y c' b‖ := fun a c =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun c' => ∑ b, ‖y c' b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ c)) (norm_nonneg _)
  calc ∑ a, ∑ b, ‖(x * y) a b‖ ≤ ∑ a, ∑ b, ∑ c, ‖x a c‖ * ‖y c b‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
    _ = ∑ a, ∑ c, ‖x a c‖ * ∑ b, ‖y c b‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a, ∑ c, ‖x a c‖ * ∑ c', ∑ b, ‖y c' b‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => h2 a c
    _ = _ := by simp only [← Finset.sum_mul]

lemma bn_eq_one_add_sum_norm (x : GL (Fin n) ℝ) : bn x = 1 + (∑ a, ∑ b, ‖x.val a b‖) + ∑ a, ∑ b, ‖x.inv a b‖ := by
  unfold bn; simp only [Finset.sum_add_distrib]; ring

lemma bn_mul_le_mul_bn (x y : GL (Fin n) ℝ) : bn (x * y) ≤ bn x * bn y := by
  rw [bn_eq_one_add_sum_norm, bn_eq_one_add_sum_norm, bn_eq_one_add_sum_norm]
  have h1 := sum_mul_le x.val y.val
  have h2 := sum_mul_le y.inv x.inv
  have e1 : (x * y).val = x.val * y.val := rfl
  have e2 : (x * y).inv = y.inv * x.inv := rfl
  rw [e1, e2]
  have p1 : 0 ≤ ∑ a, ∑ b, ‖x.val a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have p2 : 0 ≤ ∑ a, ∑ b, ‖x.inv a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have p3 : 0 ≤ ∑ a, ∑ b, ‖y.val a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have p4 : 0 ≤ ∑ a, ∑ b, ‖y.inv a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith [mul_nonneg p1 p4, mul_nonneg p2 p3]

lemma bn_le_of_Bn {C : ℝ} {g : GL (Fin n) ℝ} (h : HasEntriesBoundedBy C g) : bn g ≤ 1 + 2 * (n : ℝ) ^ 2 * C := by
  unfold bn
  have : ∑ a : Fin n, ∑ b : Fin n, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a : Fin n, ∑ b : Fin n, (2 * C) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by linarith [(h a b).1, (h a b).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  nlinarith

lemma unitary_Bn {o : GL (Fin n) ℝ} (h : IsUnitaryGL o) : HasEntriesBoundedBy 1 o := by
  have hv : o.val * o.val.transpose = 1 := by
    have h' : o.val * o.val.conjTranspose = 1 := h
    rwa [conjTranspose_eq_transpose_of_trivial] at h'
  have hi : o.inv = o.val.transpose := by
    have : o.inv = (o⁻¹).val := rfl
    rw [this]; exact (Units.inv_eq_of_mul_eq_one_right hv)
  have key : ∀ a b, ‖o.val a b‖ ≤ 1 := fun a b => by
    have e : ∑ c, o.val a c * o.val a c = 1 := by
      have := congrFun (congrFun hv a) a
      simpa [Matrix.mul_apply] using this
    have : o.val a b * o.val a b ≤ 1 := by
      rw [← e]; exact Finset.single_le_sum (f := fun c => o.val a c * o.val a c) (fun c _ => mul_self_nonneg _) (Finset.mem_univ b)
    rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.mpr this
  intro a b
  refine ⟨key a b, ?_⟩
  rw [hi]; exact key b a

lemma one_le_max_norm_inv (t : ℝˣ) : 1 ≤ max ‖t.val‖ ‖t.val‖⁻¹ := by
  rcases le_total 1 ‖t.val‖ with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ (norm_pos_iff.mpr t.ne_zero)).mpr h)

lemma max_norm_inv_le_hgt (t : Fin n → ℝˣ) (j : Fin n) : max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ hgt t := by
  unfold hgt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_max_norm_inv _)) (Finset.one_le_prod₀ (fun i _ => one_le_max_norm_inv _))

lemma one_le_height₅ (t : Fin n → ℝˣ) : 1 ≤ hgt t := Finset.one_le_prod₀ (fun i _ => one_le_max_norm_inv _)

lemma norm_diagonal_le_height (t : Fin n → ℝˣ) : bn (dg t) ≤ (1 + 2 * n) * hgt t := by
  unfold bn
  have h : ∀ a : Fin n, ∑ b : Fin n, (‖(dg t).val a b‖ + ‖(dg t).inv a b‖) ≤ 2 * hgt t := fun a => by
    rw [Finset.sum_eq_single a]
    · have := max_norm_inv_le_hgt t a
      have e1 : (dg t).val a a = (t a).val := by simp [dg]
      have e2 : (dg t).inv a a = (t a).val⁻¹ := by simp [dg]
      rw [e1, e2, norm_inv]
      linarith [le_max_left ‖(t a).val‖ ‖(t a).val‖⁻¹, le_max_right ‖(t a).val‖ ‖(t a).val‖⁻¹]
    · intro b _ hb; simp [dg, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · simp
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h1 := one_le_height₅ t
  nlinarith

end GeneralLinearForms.Proofs₂.KernelRapidDecay
