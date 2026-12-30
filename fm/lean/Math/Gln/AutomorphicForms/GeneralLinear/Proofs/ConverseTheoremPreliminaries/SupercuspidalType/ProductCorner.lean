import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.UltrametricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

def cor (δ ϖ : (v.adicCompletion k)ˣ) (x : GL (Fin m) (v.adicCompletion k)) : v.adicCompletion k :=
  ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x.val a b * δ ^ m / ϖ else 0

theorem chi_eq (δ ϖ : (v.adicCompletion k)ˣ) (u : v.adicCompletion k) (x : GL (Fin m) (v.adicCompletion k)) :
    chi v δ ϖ u x = psi (ev v ((sup 0 x + cor δ ϖ x) / u)) := rfl

theorem cor_eq (δ ϖ : (v.adicCompletion k)ˣ) (x : GL (Fin m) (v.adicCompletion k)) {a b : Fin m}
    (ha : a.val + 1 = m) (hb : b.val = 0) : cor δ ϖ x = x.val a b * δ ^ m / ϖ := by
  unfold cor
  rw [Fintype.sum_eq_single a (fun a' ha' => Finset.sum_eq_zero fun b' _ =>
      if_neg fun h => ha' (Fin.ext (by omega))),
    Fintype.sum_eq_single b (fun b' hb' => if_neg fun h => hb' (Fin.ext (by omega))), if_pos ⟨ha, hb⟩]

theorem norm_mul_pow_div (δ ϖ : (v.adicCompletion k)ˣ) (z : v.adicCompletion k) :
    ‖z * δ ^ m / ϖ‖ = ‖z‖ * ‖δ.val‖ ^ m / ‖ϖ.val‖ := by
  simp [norm_mul, norm_div, norm_pow]

theorem expo (δ ϖ : (v.adicCompletion k)ˣ) {a b : Fin m} (ha : a.val + 1 = m) (hb : b.val = 0) :
    ‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - a.val) * ‖δ.val‖ ^ m / ‖ϖ.val‖ = ‖δ.val‖ := by
  have hd : ‖δ.val‖ ≠ 0 := norm_ne_zero_iff.2 δ.ne_zero
  have hp : ‖ϖ.val‖ ≠ 0 := norm_ne_zero_iff.2 ϖ.ne_zero
  rw [← zpow_natCast, mul_assoc, ← zpow_add₀ hd, show ((b.val : ℤ) - a.val) + (m : ℤ) = 1 by omega, zpow_one]
  field_simp

theorem ent_sum (x y : GL (Fin m) (v.adicCompletion k)) (u u' : v.adicCompletion k) (a b : Fin m) :
    (x * y).val a b - u * y.val a b - u' * x.val a b = ∑ c, (x.val a c * y.val c b -
      (if c = a then u * y.val a b else 0) - (if c = b then u' * x.val a b else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), Units.val_mul, Matrix.mul_apply]

theorem sup_diff (x y : GL (Fin m) (v.adicCompletion k)) (u u' : v.adicCompletion k) :
    sup 0 (x * y) - u * sup 0 y - u' * sup 0 x = ∑ a : Fin m, ∑ b : Fin m,
      if 0 ≤ a.val ∧ a.val + 1 = b.val then (x * y).val a b - u * y.val a b - u' * x.val a b else 0 := by
  simp only [sup, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

section
variable {δ ϖ : (v.adicCompletion k)ˣ} {u u' : v.adicCompletion k} {x y : GL (Fin m) (v.adicCompletion k)}

theorem sup_term (hx : InJ v δ u x) (hy : InJ v δ u' y) {a b : Fin m} (hab : a.val + 1 = b.val) (c : Fin m) :
    ‖x.val a c * y.val c b - (if c = a then u * y.val a b else 0) -
      (if c = b then u' * x.val a b else 0)‖ < ‖δ.val‖ := by
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  have h1 : ‖δ.val‖ ^ ((b.val : ℤ) - a.val) = ‖δ.val‖ := by
    rw [show ((b.val : ℤ) - a.val) = 1 by omega, zpow_one]
  by_cases hca : c = a
  · rw [if_pos hca, if_neg (fun h => hne (hca.symm.trans h)), hca, sub_zero, ← sub_mul, norm_mul]
    have := mul_lt_mul_of_lt_of_le_of_pos (norm_nonneg _) (dg hx a) ((ent_le hy hne).trans h1.le) hd
    rwa [one_mul] at this
  by_cases hcb : c = b
  · rw [if_neg hca, if_pos hcb, hcb, sub_zero, mul_comm u', ← mul_sub, norm_mul]
    have := mul_lt_mul_of_le_of_lt_of_pos (norm_nonneg _) ((ent_le hx hne).trans h1.le) (dg hy b) hd
    rwa [mul_one] at this
  rw [if_neg hca, if_neg hcb, sub_zero, sub_zero, norm_mul]
  have hz : ∀ e : ℤ, 0 < ‖δ.val‖ ^ e := fun e => zpow_pos hd e
  have hs : ‖δ.val‖ ^ ((c.val : ℤ) - a.val) * ‖δ.val‖ ^ ((b.val : ℤ) - c.val) = ‖δ.val‖ := by
    rw [← zpow_add₀ hd.ne', show ((c.val : ℤ) - a.val) + ((b.val : ℤ) - c.val) = 1 by omega, zpow_one]
  rw [← hs]
  by_cases hlt : c < a
  · exact mul_lt_mul_of_lt_of_le_of_pos (norm_nonneg _) (ent_lt hx hlt) (ent_le hy hcb) (hz _)
  · have hbc : b < c := by
      rw [Fin.lt_def] at hlt ⊢
      have : c.val ≠ a.val := fun h => hca (Fin.ext h)
      have : c.val ≠ b.val := fun h => hcb (Fin.ext h)
      omega
    exact mul_lt_mul_of_le_of_lt_of_pos (norm_nonneg _) (ent_le hx (Ne.symm hca)) (ent_lt hy hbc) (hz _)

theorem cor_term (hB : AdeleComponentProperties k) (hϖ : Unif v ϖ) (hx : InJ v δ u x) (hy : InJ v δ u' y) {a b : Fin m}
    (hab : b < a) (hc : ∀ c : Fin m, b ≤ c ∧ c ≤ a) (c : Fin m) :
    ‖x.val a c * y.val c b - (if c = a then u * y.val a b else 0) -
      (if c = b then u' * x.val a b else 0)‖ < ‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have hz : ∀ e : ℤ, 0 < ‖δ.val‖ ^ e := fun e => zpow_pos hd e
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hne : a ≠ b := ne_of_gt hab
  by_cases hca : c = a
  · rw [if_pos hca, if_neg (fun h => hne (hca.symm.trans h)), hca, sub_zero, ← sub_mul, norm_mul]
    exact mul_lt_mul_of_le_of_lt_of_pos (norm_nonneg _) (disc hB v hϖ (dg hx a)) (ent_lt hy hab) hp
  by_cases hcb : c = b
  · rw [if_neg hca, if_pos hcb, hcb, sub_zero, mul_comm u', ← mul_sub, norm_mul, mul_comm ‖ϖ.val‖]
    exact mul_lt_mul_of_lt_of_le_of_pos (norm_nonneg _) (ent_lt hx hab) (disc hB v hϖ (dg hy b)) hp
  rw [if_neg hca, if_neg hcb, sub_zero, sub_zero, norm_mul]
  have h1 : c < a := lt_of_le_of_ne (hc c).2 hca
  have h2 : b < c := lt_of_le_of_ne (hc c).1 (Ne.symm hcb)
  have e1 := norm_le_uniformizer_mul_of_lt_zpow hB v hϖ δ _ (ent_lt hx h1)
  have e2 := norm_le_uniformizer_mul_of_lt_zpow hB v hϖ δ _ (ent_lt hy h2)
  have hs : ‖δ.val‖ ^ ((c.val : ℤ) - a.val) * ‖δ.val‖ ^ ((b.val : ℤ) - c.val) =
      ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
    rw [← zpow_add₀ hd.ne']; congr 1; ring
  calc ‖x.val a c‖ * ‖y.val c b‖ ≤ (‖ϖ.val‖ * ‖δ.val‖ ^ ((c.val : ℤ) - a.val)) *
        (‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - c.val)) :=
        mul_le_mul e1 e2 (norm_nonneg _) (mul_pos hp (hz _)).le
    _ = ‖ϖ.val‖ * (‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - a.val)) := by rw [← hs]; ring
    _ < 1 * (‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - a.val)) :=
        mul_lt_mul_of_pos_right (pi_lt hB v hϖ) (mul_pos hp (hz _))
    _ = _ := one_mul _

theorem sup_lt (hB : AdeleComponentProperties k) (hx : InJ v δ u x) (hy : InJ v δ u' y) :
    ‖sup 0 (x * y) - u * sup 0 y - u' * sup 0 x‖ < ‖δ.val‖ := by
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  rw [sup_diff]
  refine sum_lt hB v _ _ _ hd fun a _ => sum_lt hB v _ _ _ hd fun b _ => ?_
  split_ifs with h
  · rw [ent_sum]; exact sum_lt hB v _ _ _ hd fun c _ => sup_term hx hy h.2 c
  · rw [norm_zero]; exact hd

theorem sup_le' (hB : AdeleComponentProperties k) (hx : InJ v δ u x) : ‖sup 0 x‖ ≤ ‖δ.val‖ := by
  simp only [sup]
  refine sum_le hB v _ _ _ (norm_nonneg _) fun a _ => sum_le hB v _ _ _ (norm_nonneg _) fun b _ => ?_
  split_ifs with h
  · have hne : a ≠ b := fun e => by rw [e] at h; omega
    refine (ent_le hx hne).trans (le_of_eq ?_)
    rw [show ((b.val : ℤ) - a.val) = 1 by omega, zpow_one]
  · rw [norm_zero]; exact norm_nonneg _

theorem cor_le (hB : AdeleComponentProperties k) (hϖ : Unif v ϖ) (hm : 2 ≤ m) (hx : InJ v δ u x) {a b : Fin m}
    (ha : a.val + 1 = m) (hb : b.val = 0) : ‖cor δ ϖ x‖ ≤ ‖δ.val‖ := by
  have hab : b < a := Fin.lt_def.2 (by omega)
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have h := norm_le_uniformizer_mul_of_lt_zpow hB v hϖ δ _ (ent_lt hx hab)
  rw [cor_eq δ ϖ x ha hb, norm_mul_pow_div]
  refine le_of_le_of_eq ?_ (expo δ ϖ ha hb)
  rw [div_le_div_iff_of_pos_right hp]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hd.le m)

theorem cor_lt (hB : AdeleComponentProperties k) (hϖ : Unif v ϖ) (hm : 2 ≤ m) (hx : InJ v δ u x) (hy : InJ v δ u' y)
    {a b : Fin m} (ha : a.val + 1 = m) (hb : b.val = 0) :
    ‖cor δ ϖ (x * y) - u * cor δ ϖ y - u' * cor δ ϖ x‖ < ‖δ.val‖ := by
  have hab : b < a := Fin.lt_def.2 (by omega)
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have hc : ∀ c : Fin m, b ≤ c ∧ c ≤ a := fun c =>
    ⟨Fin.le_iff_val_le_val.2 (by omega), Fin.le_iff_val_le_val.2 (by have := c.isLt; omega)⟩
  have hE : ‖(x * y).val a b - u * y.val a b - u' * x.val a b‖ <
      ‖ϖ.val‖ * ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by
    rw [ent_sum]
    exact sum_lt hB v _ _ _ (mul_pos hp (zpow_pos hd _)) fun c _ => cor_term hB hϖ hx hy hab hc c
  have e : cor δ ϖ (x * y) - u * cor δ ϖ y - u' * cor δ ϖ x =
      ((x * y).val a b - u * y.val a b - u' * x.val a b) * δ ^ m / ϖ := by
    rw [cor_eq δ ϖ _ ha hb, cor_eq δ ϖ _ ha hb, cor_eq δ ϖ _ ha hb]; ring
  rw [e, norm_mul_pow_div]
  refine lt_of_lt_of_eq ?_ (expo δ ϖ ha hb)
  rw [div_lt_div_iff_of_pos_right hp]
  exact mul_lt_mul_of_pos_right hE (pow_pos hd m)
end

end GeneralLinearForms.Proofs₂.TypeCharacterMultiplicative
