import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

theorem sh_lin_add (io : ℂ_[p] →+* CC) {β : (Fin h → ℤ_[p]) → CC}
    (hl : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (a b : Fin h → ℤ_[p]) :
    β (a + b) = β a + β b := by
  rw [hl (a + b), hl a, hl b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [add_mul]

theorem sh_add_zero {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) : β 0 = 0 := by
  have := hβ 0 0; simpa using this

theorem sh_add_neg {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) (a : Fin h → ℤ_[p]) :
    β (-a) = -β a := by
  have := hβ a (-a); rw [add_neg_cancel, sh_add_zero hβ] at this; linear_combination -this

theorem sh_add_sub {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) (a b : Fin h → ℤ_[p]) :
    β (a - b) = β a - β b := by
  rw [sub_eq_add_neg, hβ, sh_add_neg hβ, sub_eq_add_neg]

theorem sh_near_refl {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ}
    (hμ : 0 ≤ μ) (x : CC) : Near β μ x x := ⟨0, by simpa [sh_add_zero hβ] using hμ⟩

theorem sh_near_symm {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ}
    {x y : CC} : Near β μ x y → Near β μ y x := by
  rintro ⟨a, ha⟩
  refine ⟨-a, ?_⟩
  have e : x - y - -β a = -(y - x - β a) := by ring
  rw [sh_add_neg hβ, e, norm_neg]; exact ha

theorem sh_near_trans [IsUltrametricDist CC] {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ} {x y z : CC} :
    Near β μ x y → Near β μ y z → Near β μ x z := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  have e : z - x - β (a + b) = (y - x - β a) + (z - y - β b) := by rw [hβ]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem sh_near_add {β : (Fin h → ℤ_[p]) → CC} {μ : ℝ}
    (hμ : 0 ≤ μ) (x : CC) (a : Fin h → ℤ_[p]) : Near β μ x (x + β a) := ⟨a, by simpa using hμ⟩

theorem sh_lin_pow (io : ℂ_[p] →+* CC) {β : (Fin h → ℤ_[p]) → CC}
    (hl : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (N : ℕ) (a : Fin h → ℤ_[p]) :
    β (((p : ℤ_[p]) ^ N) • a) = (p : CC) ^ N * β a := by
  rw [hl, hl a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [map_mul, map_pow, map_natCast, mul_assoc]

theorem sh_small_pow (io : ℂ_[p] →+* CC) {β : (Fin h → ℤ_[p]) → CC}
    (hl : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (hp : ‖(p : CC)‖ < 1)
    {μ : ℝ} (hμ : 0 < μ) (a : Fin h → ℤ_[p]) : ∃ N : ℕ, ‖β (((p : ℤ_[p]) ^ N) • a)‖ ≤ μ := by
  by_cases h0 : β a = 0
  · exact ⟨0, by simp [h0, hμ.le]⟩
  have hn : 0 < ‖β a‖ := norm_pos_iff.2 h0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hμ hn) hp
  refine ⟨N, ?_⟩
  rw [sh_lin_pow io hl, norm_mul, norm_pow]
  have := mul_lt_mul_of_pos_right hN hn
  rw [div_mul_cancel₀ _ hn.ne'] at this
  exact this.le

end
end AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
