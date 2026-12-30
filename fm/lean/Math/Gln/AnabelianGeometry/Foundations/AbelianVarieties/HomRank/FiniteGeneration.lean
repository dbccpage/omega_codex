import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.Saturation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.PadicIndependence

noncomputable section

open Classical

namespace PadicSections.G.PadicNormPowBound

open Matrix PadicSections.G.HomRankSetup

variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {n n' : Type} [Fintype n] [Fintype n']

theorem exists_pow_mul (x : ℚ_[l]) : ∃ K : ℕ, ‖(l : ℚ_[l]) ^ K * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨x.valuation.natAbs, ?_⟩
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx, ← zpow_add₀ hl0]
    apply zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
    omega

theorem norm_pow_le (m : ℕ) : ‖(l : ℚ_[l]) ^ m‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by rw [Padic.norm_p]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le))

theorem cl1 {H : Set A} (hH : 0 ∈ H ∧ ∀ u ∈ H, ∀ w ∈ H, u + w ∈ H ∧ -u ∈ H)
    (hfin : Module.Finite ℤ (sub0 H hH)) :
    ∃ S : Finset A, ↑S ⊆ H ∧ H ⊆ (AddSubgroup.closure (↑S : Set A) : Set A) := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · intro u hu
    have hmem : (⟨u, hu⟩ : sub0 H hH) ∈ Submodule.span ℤ (s : Set (sub0 H hH)) := by rw [hs]; trivial
    show ((⟨u, hu⟩ : sub0 H hH) : A) ∈ _
    refine Submodule.span_induction
      (p := fun (x : sub0 H hH) _ => (x : A) ∈ AddSubgroup.closure (↑(s.image Subtype.val) : Set A)) ?_ ?_ ?_ ?_ hmem
    · intro x hx
      exact AddSubgroup.subset_closure (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    · exact zero_mem _
    · intro x y _ _ hx hy
      rw [AddSubgroup.coe_add]; exact add_mem hx hy
    · intro a x _ hx
      rw [AddSubgroup.coe_zsmul]; exact zsmul_mem hx a

end PadicSections.G.PadicNormPowBound
