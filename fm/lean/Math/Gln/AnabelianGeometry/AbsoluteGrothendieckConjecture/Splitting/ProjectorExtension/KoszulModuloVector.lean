import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulDegreeThree

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open MvPowerSeries
noncomputable section
variable {K : Type} [CommRing K] [IsDomain K] {h R : ℕ}

local notation "Λ" => MvPowerSeries (Fin h) K

theorem koszul_exact_degree_one_mod_vector (ρ : Fin R → Λ) {r0 : Fin R} (h0 : ρ r0 ≠ 0) {a b c : Fin h} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (v : Fin h → Fin R → Λ) (hv : ∀ k l, ∃ e : Λ, ∀ r, X k * v l r - X l * v k r = e * ρ r) :
    ∃ (t : Fin R → Λ) (s : Fin h → Λ), ∀ k r, v k r = X k * t r + s k * ρ r := by
  choose e he using hv
  have hcoc : ∀ i j l, X i * e j l - X j * e i l + X l * e i j = 0 := by
    intro i j l
    apply mul_left_cancel₀ h0
    linear_combination -(X i) * he j l r0 + (X j) * he i l r0 - (X l) * he i j r0
  obtain ⟨s, hs⟩ := koszul_exact_degree_two (fun r => (X r : Λ)) hab hca hcb exists_sum_mul_X_eq_X e hcoc
  have key : ∀ r, ∃ t : Λ, ∀ k, v k r - s k * ρ r = t * X k := by
    intro r
    obtain ⟨t, ht⟩ := koszul_exact_degree_one (fun r => (X r : Λ)) hab exists_sum_mul_X_eq_X (fun k => v k r - s k * ρ r)
      (fun i j => by linear_combination he i j r + ρ r * hs i j)
    exact ⟨t, fun k => by simpa using congrFun ht k⟩
  choose t ht using key
  exact ⟨t, s, fun k r => by linear_combination ht r k⟩

theorem koszul_exact_degree_two_mod_vector (ρ : Fin R → Λ) {r0 : Fin R} (h0 : ρ r0 ≠ 0) {a b c d : Fin h} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (n : Fin h → Fin h → Fin R → Λ)
    (hn : ∀ j k l, ∃ e : Λ, ∀ r, X j * n k l r - X k * n j l r + X l * n j k r = e * ρ r) :
    ∃ (m : Fin h → Fin R → Λ) (s : Fin h → Fin h → Λ), ∀ k l r,
      n k l r = X k * m l r - X l * m k r + s k l * ρ r := by
  choose e he using hn
  have hcoc : ∀ i j k l, X i * e j k l - X j * e i k l + X k * e i j l - X l * e i j k = 0 := by
    intro i j k l
    apply mul_left_cancel₀ h0
    linear_combination -(X i) * he j k l r0 + (X j) * he i k l r0 - (X k) * he i j l r0 + (X l) * he i j k r0
  obtain ⟨s, hs⟩ := koszul_exact_degree_three_variables hab hca hcb hda hdb hdc e hcoc
  have key : ∀ r, ∃ m : Fin h → Λ, ∀ k l, n k l r - s k l * ρ r = X k * m l - X l * m k := by
    intro r
    exact koszul_exact_degree_two (fun r => (X r : Λ)) hab hca hcb exists_sum_mul_X_eq_X (fun k l => n k l r - s k l * ρ r)
      (fun i j l => by linear_combination he i j l r + ρ r * hs i j l)
  choose m hm using key
  exact ⟨fun l r => m r l, s, fun k l r => by linear_combination hm r k l⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
