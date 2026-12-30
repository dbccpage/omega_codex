import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.PowerNormStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Cells

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pc1_hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem pc1_hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem prime_zpow_neg_add (a b : ℕ) :
    (p : ℝ) ^ (-((a + b : ℕ) : ℤ)) = (p : ℝ) ^ (-(a : ℤ)) * (p : ℝ) ^ (-(b : ℤ)) := by
  rw [← zpow_add₀ pc1_hp0.ne']; congr 1; push_cast; ring

theorem padicInt_norm_sub_le_max (a b : ℤ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem pc1_lt_one {z : ℤ_[p]} (h : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) :=
  (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).2 (by simpa using h)

theorem pc1_norm_one {z : ℤ_[p]} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one z) ?_
  by_contra hz
  rw [not_le] at hz
  have : ‖(1 : ℤ_[p])‖ ≤ max ‖z‖ ‖z - 1‖ := by
    calc ‖(1 : ℤ_[p])‖ = ‖z - (z - 1)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := padicInt_norm_sub_le_max (p := p) z (z - 1)
  rw [norm_one] at this
  exact absurd this (not_le.2 (max_lt hz h))

theorem pc1_dom {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) : ‖a‖ ≤ ‖a + b‖ := by
  have e : a = (a + b) - b := by ring
  have : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    conv_lhs => rw [e]
    exact padicInt_norm_sub_le_max _ _
  rcases le_max_iff.1 this with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 h)

theorem pc1_b_norm (k : ℕ) (hk : 1 ≤ k) : ‖(1 + (p : ℤ_[p]) ^ k)‖ = 1 := by
  apply pc1_norm_one
  rw [add_sub_cancel_left, PadicInt.norm_p_pow]
  exact zpow_lt_one_of_neg₀ pc1_hp1 (by omega)

theorem pc1_pow_sub (hP : NormOneAddPowPowSubOne p) {k : ℕ} (hk : 2 ≤ k) (β β' : ℕ) :
    ‖(1 + (p : ℤ_[p]) ^ k) ^ β - (1 + (p : ℤ_[p]) ^ k) ^ β'‖ =
      ‖(β : ℤ_[p]) - β'‖ * (p : ℝ) ^ (-(k : ℤ)) := by
  wlog h : β' ≤ β generalizing β β'
  · rw [norm_sub_rev, this β' β (by omega), norm_sub_rev]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (1 + (p : ℤ_[p]) ^ k) ^ (β' + d) - (1 + (p : ℤ_[p]) ^ k) ^ β' =
      (1 + (p : ℤ_[p]) ^ k) ^ β' * ((1 + (p : ℤ_[p]) ^ k) ^ d - 1) := by ring
  rw [e, norm_mul, norm_pow, pc1_b_norm k (by omega), one_pow, one_mul, hP k d hk]
  congr 2
  push_cast; ring

section Lat
variable {ι : Type} [Fintype ι]

theorem pc1_end_cont (Ψ : Module.End ℤ_[p] (Lat p ι)) : Continuous Ψ :=
  continuous_pi fun i => continuous_lattice_form ((LinearMap.proj i : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]).comp Ψ)

theorem pc1_inv_pow {μ : Dist p (Lat p ι)} {Ψ : Module.End ℤ_[p] (Lat p ι)} (hI : Inv p μ Ψ) :
    ∀ (τ : ℕ) (h h' : LocallyConstant (Lat p ι) ℂ_[p]), (∀ x, h' x = h ((Ψ ^ τ) x)) →
      μ h' = μ h := by
  intro τ
  induction τ with
  | zero =>
    intro h h' hh
    congr 1; ext x; rw [hh, pow_zero]; rfl
  | succ n ih =>
    intro h h' hh
    let h₁ : LocallyConstant (Lat p ι) ℂ_[p] :=
      LocallyConstant.comap ⟨Ψ, pc1_end_cont Ψ⟩ h
    have e1 : μ h₁ = μ h := hI h h₁ (fun x => rfl)
    rw [← e1]
    exact ih h₁ h' (fun x => by rw [hh, pow_succ']; rfl)

theorem pc1_lin_ext (L s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ : Lat p ι) (he : s e₁ = 1) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ z ∈ FormCongruentOneSet p s k, ‖L z‖ ≤ r) (y : Lat p ι) : ‖L y‖ ≤ r := by
  have h1 : e₁ ∈ FormCongruentOneSet p s k := by
    show ‖s e₁ - 1‖ ≤ _
    rw [he, sub_self, norm_zero]; exact (prime_zpow_pos _).le
  have h2 : y - s y • e₁ + e₁ ∈ FormCongruentOneSet p s k := by
    show ‖s (y - s y • e₁ + e₁) - 1‖ ≤ _
    rw [map_add, map_sub, map_smul, he, smul_eq_mul, mul_one,
      show s y - s y + 1 - 1 = (0 : ℤ_[p]) by ring, norm_zero]
    exact (prime_zpow_pos _).le
  have key : L y = s y * L e₁ + (L (y - s y • e₁ + e₁) - L e₁) := by
    simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring
  rw [key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖s y‖ * ‖L e₁‖ ≤ 1 * r := mul_le_mul (PadicInt.norm_le_one _) (h e₁ h1) (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  · exact (padicInt_norm_sub_le_max _ _).trans (max_le (h _ h2) (h e₁ h1))

end Lat
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
