import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open MvPowerSeries
noncomputable section
variable {K : Type} [CommRing K] [IsDomain K] {h : ℕ}

local notation "Λ" => MvPowerSeries (Fin h) K

theorem coeff_add_single_X_mul (c : Fin h) (f : Λ) (m : Fin h →₀ ℕ) :
    coeff (m + Finsupp.single c 1) (X c * f) = coeff m f := by
  rw [mul_comm, X, coeff_add_mul_monomial, mul_one]

def ex_Z (a b : Fin h) (f : Λ) : Prop := ∀ m : Fin h →₀ ℕ, m a = 0 → m b = 0 → coeff m f = 0

theorem ex_Z_of (a b : Fin h) (f : Λ) (hz : ex_Z a b f) : ∃ c0 c1 : Λ, f = X a * c0 + X b * c1 := by
  classical
  let g : Λ := fun m => if m a = 0 then coeff m f else 0
  have hg : ∀ m, coeff m g = if m a = 0 then coeff m f else 0 := fun m => rfl
  obtain ⟨c0, e0⟩ : X a ∣ f - g := by
    rw [X_dvd_iff]; intro m hm; simp [hg, hm]
  obtain ⟨c1, e1⟩ : X b ∣ g := by
    rw [X_dvd_iff]; intro m hm; rw [hg]; split_ifs with h1
    · exact hz m h1 hm
    · rfl
  exact ⟨c0, c1, by rw [← e0, ← e1]; ring⟩

theorem ex_Z_X (a b : Fin h) (f : Λ) : ex_Z a b (X a * f) ∧ ex_Z a b (X b * f) := by
  have key : ∀ c : Fin h, (X c ∣ X c * f) := fun c => dvd_mul_right _ _
  refine ⟨fun m ha _ => ?_, fun m _ hb => ?_⟩
  · exact (X_dvd_iff.mp (key a)) m ha
  · exact (X_dvd_iff.mp (key b)) m hb

theorem ex_Z_cancel {a b c : Fin h} (hca : c ≠ a) (hcb : c ≠ b) (f : Λ) (hz : ex_Z a b (X c * f)) :
    ex_Z a b f := by
  intro m ha hb
  have := hz (m + Finsupp.single c 1) (by simp [ha, Finsupp.single_apply, hca])
    (by simp [hb, Finsupp.single_apply, hcb])
  rwa [coeff_add_single_X_mul] at this

theorem ex_dvd_cancel {a b : Fin h} (hab : a ≠ b) (f : Λ) (hd : X a ∣ X b * f) : X a ∣ f := by
  rw [X_dvd_iff] at hd ⊢
  intro m hm
  have := hd (m + Finsupp.single b 1) (by simp [hm, Finsupp.single_apply, hab])
  rwa [coeff_add_single_X_mul] at this

theorem ex_X_ne (a : Fin h) : (X a : Λ) ≠ 0 := by
  intro e
  have := congrArg (coeff (Finsupp.single a 1)) e
  simp [coeff_X] at this

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
