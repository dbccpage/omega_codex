import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

noncomputable section

namespace PadicSections
namespace G

private theorem hMaxCc_aux {k : Type} [Field k] {g : ℕ} (T : Finset (Fin g)) :
    ∀ φ : MvPowerSeries (Fin g) k,
      (∀ m : Fin g →₀ ℕ, (∀ i ∈ T, m i = 0) → MvPowerSeries.coeff m φ = 0) →
      φ ∈ VariablesIdeal₂ k g := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro φ h
    have : φ = 0 := by
      ext m
      simpa using h m (by simp)
    rw [this]; exact Ideal.zero_mem _
  | @insert s T hs ih =>
    intro φ h
    let ψ : MvPowerSeries (Fin g) k := fun m => if m s = 0 then MvPowerSeries.coeff m φ else 0
    have hψ : ∀ m, MvPowerSeries.coeff m ψ = if m s = 0 then MvPowerSeries.coeff m φ else 0 :=
      fun m => rfl
    have h1 : ψ ∈ VariablesIdeal₂ k g := by
      apply ih
      intro m hm
      rw [hψ]
      split_ifs with hms
      · apply h m
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hms
        · exact hm i hi
      · rfl
    have h2 : φ - ψ ∈ VariablesIdeal₂ k g := by
      have hd : (MvPowerSeries.X s : MvPowerSeries (Fin g) k) ∣ φ - ψ := by
        rw [MvPowerSeries.X_dvd_iff]
        intro m hm
        rw [map_sub, hψ, if_pos hm, sub_self]
      obtain ⟨q, hq⟩ := hd
      rw [hq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩)
    simpa using Ideal.add_mem _ h2 h1

theorem hMax_of_cc {k : Type} [Field k] {g : ℕ} (f : MvPowerSeries (Fin g) k)
    (h : MvPowerSeries.constantCoeff f = 0) : f ∈ VariablesIdeal₂ k g := by
  classical
  apply hMaxCc_aux Finset.univ f
  intro m hm
  have : m = 0 := by
    ext i
    simpa using hm i (Finset.mem_univ i)
  subst this
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h

end G
end PadicSections

end
