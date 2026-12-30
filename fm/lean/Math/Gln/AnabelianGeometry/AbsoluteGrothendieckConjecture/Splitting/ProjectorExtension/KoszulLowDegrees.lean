import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulLemmas

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open MvPowerSeries
noncomputable section
variable {K : Type} [CommRing K] [IsDomain K] {h R : ℕ}

local notation "Λ" => MvPowerSeries (Fin h) K

theorem koszul_exact_degree_one (ρ : Fin R → Λ) {a b : Fin h} (hab : a ≠ b)
    (hg : ∀ k : Fin h, ∃ g : Fin R → Λ, ∑ r, g r * ρ r = X k) (x : Fin R → Λ)
    (hx : ∀ i j, ρ i * x j = ρ j * x i) : ∃ c : Λ, x = c • ρ := by
  obtain ⟨ga, ea⟩ := hg a
  obtain ⟨gb, eb⟩ := hg b
  have kk : ∀ (k : Fin h) (g : Fin R → Λ), ∑ r, g r * ρ r = X k → ∀ j, X k * x j = ρ j * ∑ r, g r * x r := by
    intro k g e j
    rw [← e, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hx r j]; ring
  obtain ⟨j, hj⟩ : ∃ j, ρ j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ex_X_ne (K := K) a
    rw [← ea]; simp [hc]
  have hab' : X b * ∑ r, ga r * x r = X a * ∑ r, gb r * x r := by
    apply mul_left_cancel₀ hj
    have h1 := kk a ga ea j
    have h2 := kk b gb eb j
    linear_combination -(X b) * h1 + (X a) * h2
  obtain ⟨c, hc⟩ := ex_dvd_cancel hab _ (Dvd.intro _ hab'.symm)
  refine ⟨c, funext fun i => ?_⟩
  have h1 := kk a ga ea i
  rw [hc] at h1
  apply mul_left_cancel₀ (ex_X_ne (K := K) a)
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination h1

theorem ex_Z_sub (a b : Fin h) (f g : Λ) (hf : ex_Z a b f) (hg : ex_Z a b g) : ex_Z a b (f - g) := by
  intro m ha hb; simp [hf m ha hb, hg m ha hb]

theorem koszul_exact_degree_two (ρ : Fin R → Λ) {a b c : Fin h} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hg : ∀ k : Fin h, ∃ g : Fin R → Λ, ∑ r, g r * ρ r = X k) (w : Fin R → Fin R → Λ)
    (hw : ∀ i j l, ρ i * w j l - ρ j * w i l + ρ l * w i j = 0) :
    ∃ z : Fin R → Λ, ∀ i j, w i j = ρ i * z j - ρ j * z i := by
  have kk : ∀ (k : Fin h) (g : Fin R → Λ), ∑ r, g r * ρ r = X k → ∀ i j,
      X k * w i j = ρ i * (-∑ l, w j l * g l) - ρ j * (-∑ l, w i l * g l) := by
    intro k g e i j
    have e1 : ∑ l, g l * (ρ i * w j l - ρ j * w i l + ρ l * w i j) =
        ρ i * ∑ l, w j l * g l - ρ j * ∑ l, w i l * g l + (∑ l, g l * ρ l) * w i j := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, Finset.sum_eq_zero fun l _ => by rw [hw i j l, mul_zero]] at e1
    linear_combination -e1
  obtain ⟨ga, ea⟩ := hg a
  obtain ⟨gb, eb⟩ := hg b
  obtain ⟨gc, ec⟩ := hg c
  obtain ⟨za, hza⟩ : ∃ za : Fin R → Λ, za = fun j => -∑ l, w j l * ga l := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ zb : Fin R → Λ, zb = fun j => -∑ l, w j l * gb l := ⟨_, rfl⟩
  have ka : ∀ i j, X a * w i j = ρ i * za j - ρ j * za i := by rw [hza]; exact kk a ga ea
  have kb : ∀ i j, X b * w i j = ρ i * zb j - ρ j * zb i := by rw [hzb]; exact kk b gb eb
  obtain ⟨e, he⟩ := koszul_exact_degree_one ρ hab hg (fun r => X b * za r - X a * zb r) (fun i j => by
    linear_combination -(X b) * ka i j + (X a) * kb i j)
  have hy : ∀ r, X b * za r - X a * zb r = e * ρ r := fun r => by
    have := congrFun he r
    simpa using this
  have hz : ex_Z a b (X c * e) := by
    have : X c * e = X b * ∑ r, gc r * za r - X a * ∑ r, gc r * zb r := by
      rw [← ec, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      linear_combination -(gc r) * hy r
    rw [this]
    exact ex_Z_sub a b _ _ (ex_Z_X a b _).2 (ex_Z_X a b _).1
  obtain ⟨c0, c1, hc⟩ := ex_Z_of a b e (ex_Z_cancel hca hcb e hz)
  have ht : ∀ r, X a ∣ za r - c1 * ρ r := fun r => by
    apply ex_dvd_cancel hab
    refine ⟨zb r + c0 * ρ r, ?_⟩
    have := hy r
    rw [hc] at this
    linear_combination this
  choose t ht using ht
  refine ⟨t, fun i j => ?_⟩
  apply mul_left_cancel₀ (ex_X_ne (K := K) a)
  have := ka i j
  linear_combination this + ρ i * ht j - ρ j * ht i

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
