import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionUnits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

section pure
variable {R : Type} [CommRing R] {m : ℕ}

def LastIndex₅ (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

theorem val_add_one_eq_iff_eq_La (hm : 0 < m) (a : Fin m) : a.val + 1 = m ↔ a = LastIndex₅ hm := by
  rw [Fin.ext_iff]; simp only [LastIndex₅]; omega

theorem lastEntry_eq_apply_lastIndex {α : Type} [AddCommMonoid α] (hm : 0 < m) (x : Fin m → α) : lastEntry x = x (LastIndex₅ hm) := by
  unfold lastEntry
  simp only [val_add_one_eq_iff_eq_La hm]
  rw [Finset.sum_ite_eq' Finset.univ (LastIndex₅ hm) x]; simp

theorem lastRow_eq_val_lastIndex (hm : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val (LastIndex₅ hm) := lastEntry_eq_apply_lastIndex hm _

theorem kap (hm : 0 < m) (ρ : Fin m → R) (c : R) (hc : c * ρ (LastIndex₅ hm) = 1) : ∃ κ : GL (Fin m) R,
    ρ ᵥ* κ.val = lastRow₄ (1 : GL (Fin m) R) ∧
    (∀ a b, κ.val a b = if a = LastIndex₅ hm then (if b = LastIndex₅ hm then c else -c * ρ b) else if a = b then 1 else 0) ∧
    ∀ a b, κ.inv a b = if a = LastIndex₅ hm then ρ b else if a = b then 1 else 0 := by
  set L := LastIndex₅ hm
  let K0 : Matrix (Fin m) (Fin m) R := of fun a b => if a = L then ρ b else if a = b then 1 else 0
  let K1 : Matrix (Fin m) (Fin m) R := of fun a b => if a = L then (if b = L then c else -c * ρ b) else if a = b then 1 else 0
  have h10 : K1 * K0 = 1 := by
    ext a b
    rw [mul_apply]
    by_cases ha : a = L
    · have : ∀ x, K1 a x * K0 x b = (if x = L then c * ρ b else 0) + (if x = b then (if b = L then 0 else -c * ρ b) else 0) := by
        intro x
        simp only [K1, K0, of_apply, ha, if_true]
        by_cases hx : x = L
        · by_cases hb : x = b
          · subst hb; simp [hx]
          · have hb2 : L ≠ b := fun e => hb (hx.trans e)
            simp [hx, hb2]
        · by_cases hb : x = b
          · subst hb; simp [hx]
          · simp [hx, hb]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hb : b = L
      · rw [ha, hb]; simp [hc]
      · have : L ≠ b := fun e => hb e.symm
        simp [hb, ha, one_apply, this]
    · have : ∀ x, K1 a x * K0 x b = if x = a then K0 a b else 0 := by
        intro x
        simp only [K1, of_apply, ha, if_false]
        by_cases hx : x = a
        · subst hx; simp
        · have : a ≠ x := fun e => hx e.symm
          simp [hx, this]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [K0, ha, one_apply]
  have h01 : K0 * K1 = 1 := mul_eq_one_comm.mp h10
  refine ⟨⟨K1, K0, h10, h01⟩, ?_, fun a b => rfl, fun a b => rfl⟩
  rw [lastRow_eq_val_lastIndex hm]
  ext b
  have := congrFun (congrFun h01 L) b
  rw [mul_apply] at this
  simp only [K0, of_apply, if_true] at this
  simpa [vecMul, dotProduct] using this
end pure

section loc
variable {K : Type} [NormedField K] {m : ℕ}

theorem loc (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hm : 0 < m) (μ : ℝ) (hμ : μ < 1) (ρ : Fin m → K)
    (hρ : ∀ b, ‖ρ b - (1 : Matrix (Fin m) (Fin m) K) (LastIndex₅ hm) b‖ ≤ μ) : ∃ κ : GL (Fin m) K,
    ρ ᵥ* κ.val = lastRow₄ (1 : GL (Fin m) K) ∧ ∀ a b, ‖(κ.val - 1) a b‖ ≤ μ ∧ ‖κ.val a b‖ ≤ 1 ∧ ‖κ.inv a b‖ ≤ 1 := by
  set L := LastIndex₅ hm
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (hρ L)
  have hL : ‖ρ L - 1‖ ≤ μ := by simpa using hρ L
  have hb : ∀ b, b ≠ L → ‖ρ b‖ ≤ μ := fun b hb => by
    have : L ≠ b := fun e => hb e.symm
    simpa [one_apply, this] using hρ b
  have h1 : ‖ρ L‖ = 1 := by
    apply le_antisymm
    · have := hu (ρ L - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (hL.trans hμ.le) le_rfl)
    · have := hu (ρ L) (1 - ρ L)
      rw [add_sub_cancel, norm_one, norm_sub_rev] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · linarith
  have hne : ρ L ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hc1 : ‖(ρ L)⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  obtain ⟨κ, e1, e2, e3⟩ := kap hm ρ (ρ L)⁻¹ (inv_mul_cancel₀ hne)
  have key : ∀ a b, ‖(κ.val - 1) a b‖ ≤ μ := by
    intro a b
    rw [Matrix.sub_apply, e2]
    by_cases ha : a = L
    · rw [if_pos ha]
      by_cases hb' : b = L
      · rw [if_pos hb', ha, hb', one_apply_eq]
        have : (ρ L)⁻¹ - 1 = (ρ L)⁻¹ * (1 - ρ L) := by field_simp
        rw [this, norm_mul, hc1, one_mul, norm_sub_rev]; exact hL
      · have : L ≠ b := fun e => hb' e.symm
        rw [if_neg hb', ha, one_apply_ne this, sub_zero, neg_mul, norm_neg, norm_mul, hc1, one_mul]
        exact hb b hb'
    · rw [if_neg ha, one_apply, sub_self, norm_zero]; exact hμ0
  have n1 : ∀ a b : Fin m, ‖(1 : Matrix (Fin m) (Fin m) K) a b‖ ≤ 1 := fun a b => by
    by_cases h : a = b <;> simp [one_apply, h]
  refine ⟨κ, e1, fun a b => ⟨key a b, ?_, ?_⟩⟩
  · have := hu ((κ.val - 1) a b) ((1 : Matrix (Fin m) (Fin m) K) a b)
    rw [Matrix.sub_apply, sub_add_cancel] at this
    exact this.trans (max_le ((key a b).trans hμ.le) (n1 a b))
  · rw [e3]
    by_cases ha : a = L
    · rw [if_pos ha]
      have := hu (ρ b - (1 : Matrix (Fin m) (Fin m) K) L b) ((1 : Matrix (Fin m) (Fin m) K) L b)
      rw [sub_add_cancel] at this
      exact this.trans (max_le ((hρ b).trans hμ.le) (n1 L b))
    · rw [if_neg ha]; simpa [one_apply] using n1 a b
end loc

end GeneralLinearForms.Proofs₂.TestFunctionUnits
