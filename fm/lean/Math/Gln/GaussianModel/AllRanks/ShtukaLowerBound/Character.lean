import Gln.GaussianModel.AllRanks.TestFunctions.Defs

namespace Grand.Lower
open 𝔸 Matrix
variable {n : ℕ} {G : Type*} [Group G] {C : ℝ}

theorem le_one_of_pow (χ : G →* ℝ) {g : G} (h : ∀ j : ℕ, χ (g ^ j) ≤ C) : χ g ≤ 1 :=
  not_lt.1 fun l => let ⟨j, big⟩ := pow_unbounded_of_one_lt C l; big.not_ge (map_pow χ g j ▸ h j)

theorem eq_one_of_le (χ : G →* ℝ) {g : G} (p : 0 ≤ χ g) (a : χ g ≤ 1) (b : χ g⁻¹ ≤ 1) : χ g = 1 :=
  a.antisymm (by simpa only [← map_mul, mul_inv_cancel, map_one] using mul_le_of_le_one_right p b)

theorem eq_one_of_two (χ : {t : ℝ // 0 < t} →* ℝ) (p : ∀ t, 0 ≤ χ t) (two : χ ⟨2, two_pos⟩ = 1) (le : ∀ t, t.1 ∈ Set.Icc 1 2 → χ t ≤ C) (t) : χ t = 1 := by
  have all (t) : χ t ≤ C := by
    obtain ⟨j, a, b⟩ := exists_mem_Ico_zpow t.2 one_lt_two
    have z : (0 : ℝ) < 2 ^ j := by positivity
    have e : (t / ⟨2, two_pos⟩ ^ j).1 = t.1 / 2 ^ j := congrArg (t.1 / ·) (map_zpow (⟨⟨(↑), rfl⟩, fun _ _ => rfl⟩ : {t : ℝ // 0 < t} →* ℝ) ⟨2, two_pos⟩ j)
    simpa [two] using le _ (e.symm.subst (motive := (· ∈ Set.Icc 1 2)) ⟨(one_le_div z).2 a, (div_le_iff₀' z).2 (b.le.trans_eq (zpow_add_one₀ two_ne_zero j))⟩)
  exact eq_one_of_le χ (p t) (le_one_of_pow χ fun _ => all _) (le_one_of_pow χ fun _ => all _)

end Grand.Lower
