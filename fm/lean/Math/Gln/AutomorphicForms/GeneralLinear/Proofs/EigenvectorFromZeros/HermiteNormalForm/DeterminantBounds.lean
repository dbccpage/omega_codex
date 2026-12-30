import Mathlib

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence

variable {F : Type} [NormedField F] [IsUltrametricDist F]

def Res (π : F) (e : ℕ) (c : ℝ) (T : Finset F) : Prop :=
  (T.card : ℝ) = c ∧ (∀ t ∈ T, ‖t‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃! t, t ∈ T ∧ ‖x - t‖ ≤ ‖π‖ ^ e

theorem res_succ {π : F} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) {e : ℕ} {c Q : ℝ} {T T1 : Finset F} (h : Res π e c T)
    (h1 : Res π 1 Q T1) : ∃ T', Res π (e + 1) (c * Q) T' := by
  classical
  obtain ⟨hc, hi, hu⟩ := h
  obtain ⟨hc1, hi1, hu1⟩ := h1
  have ρ0 : 0 < ‖π‖ ^ e := pow_pos (norm_pos_iff.2 hπ0) e
  have pe0 : π ^ e ≠ 0 := pow_ne_zero e hπ0
  have id1 : ∀ x t s : F, ‖x - (t + π ^ e * s)‖ = ‖π‖ ^ e * ‖(x - t) / π ^ e - s‖ := fun x t s => by
    rw [← norm_pow, ← norm_mul]; congr 1; field_simp; ring
  have k1 : ∀ x t s : F, ‖s‖ ≤ 1 → ‖x - (t + π ^ e * s)‖ ≤ ‖π‖ ^ (e + 1) →
      ‖x - t‖ ≤ ‖π‖ ^ e ∧ ‖(x - t) / π ^ e - s‖ ≤ ‖π‖ ^ 1 := by
    intro x t s hs hx
    constructor
    · have : x - t = (x - (t + π ^ e * s)) + π ^ e * s := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.trans ?_) ?_)
      · rw [pow_succ]; exact mul_le_of_le_one_right ρ0.le hπ1
      · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right ρ0.le hs
    · rw [id1, pow_succ] at hx; rw [pow_one]; exact le_of_mul_le_mul_left hx ρ0
  have zi : ∀ x t : F, ‖x - t‖ ≤ ‖π‖ ^ e → ‖(x - t) / π ^ e‖ ≤ 1 := fun x t h => by
    rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h ρ0.le
  have uq : ∀ x, ‖x‖ ≤ 1 → ∀ p ∈ T ×ˢ T1, ∀ p' ∈ T ×ˢ T1, ‖x - (p.1 + π ^ e * p.2)‖ ≤ ‖π‖ ^ (e + 1) →
      ‖x - (p'.1 + π ^ e * p'.2)‖ ≤ ‖π‖ ^ (e + 1) → p = p' := by
    rintro x hx ⟨t, s⟩ hp ⟨t', s'⟩ hp' h h'
    rw [Finset.mem_product] at hp hp'
    obtain ⟨a1, a2⟩ := k1 x t s (hi1 s hp.2) h
    obtain ⟨b1, b2⟩ := k1 x t' s' (hi1 s' hp'.2) h'
    have e1 : t = t' := (hu x hx).unique ⟨hp.1, a1⟩ ⟨hp'.1, b1⟩
    subst e1
    have e2 : s = s' := (hu1 _ (zi x t a1)).unique ⟨hp.2, a2⟩ ⟨hp'.2, b2⟩
    rw [e2]
  have fi : ∀ p ∈ T ×ˢ T1, ‖p.1 + π ^ e * p.2‖ ≤ 1 := fun p hp => by
    rw [Finset.mem_product] at hp
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hi _ hp.1) ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hπ1) (norm_nonneg _) (hi1 _ hp.2)
  have p0 : 0 ≤ ‖π‖ ^ (e + 1) := pow_nonneg (norm_nonneg _) _
  refine ⟨(T ×ˢ T1).image fun p => p.1 + π ^ e * p.2, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product, Nat.cast_mul, hc, hc1]
    intro p hp p' hp' hpp
    have hpp' : p.1 + π ^ e * p.2 = p'.1 + π ^ e * p'.2 := hpp
    exact uq _ (fi p hp) p hp p' hp' (by rw [sub_self, norm_zero]; exact p0)
      (by rw [hpp', sub_self, norm_zero]; exact p0)
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    exact fi p hp
  · intro x hx
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := hu x hx
    obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hu1 _ (zi x t ht')
    have hts : (t, s) ∈ T ×ˢ T1 := Finset.mem_product.2 ⟨ht, hs⟩
    have hb : ‖x - (t + π ^ e * s)‖ ≤ ‖π‖ ^ (e + 1) := by
      rw [id1, pow_succ]; rw [pow_one] at hs'; exact mul_le_mul_of_nonneg_left hs' ρ0.le
    refine ⟨t + π ^ e * s, ⟨Finset.mem_image.2 ⟨(t, s), hts, rfl⟩, hb⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    rw [uq x hx p hp (t, s) hts hy' hb]

theorem res_all {π : F} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) {Q : ℝ} {T1 : Finset F} (h1 : Res π 1 Q T1) (e : ℕ) :
    ∃ T, Res π e (Q ^ e) T := by
  induction e with
  | zero =>
    refine ⟨{0}, by simp, by simp, fun x hx => ⟨0, by simpa using hx, ?_⟩⟩
    rintro y ⟨hy, -⟩
    simpa using hy
  | succ e ih =>
    obtain ⟨T, hT⟩ := ih
    rw [pow_succ]
    exact res_succ hπ0 hπ1 hT h1

variable {n : ℕ}

theorem det_le {A : Matrix (Fin n) (Fin n) F} (h : ∀ a b, ‖A a b‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simpa using this

theorem inv_le (x : GL (Fin n) F) (h : ∀ a b, ‖x.val a b‖ ≤ 1) (a b : Fin n) : ‖x.inv a b‖ ≤ ‖x.val.det‖⁻¹ := by
  have e : x.inv = (x.val)⁻¹ := by rw [Units.inv_eq_val_inv, Matrix.coe_units_inv]
  rw [e, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv]
  refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) ?_
  rw [Matrix.adjugate_apply]
  refine det_le fun c d => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
