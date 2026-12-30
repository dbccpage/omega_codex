import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.KoszulRelations

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries

section
variable {σ R ι : Type} [CommRing R] [IsDomain R] [Fintype ι]

theorem ex_vec_ne {i0 : σ} (r c0 : ι → MvPowerSeries σ R) (h0 : X i0 = ∑ j : ι, c0 j * r j) :
    ∃ i : ι, r i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply ex_X_ne_zero (R := R) i0
  rw [h0]
  simp [hc]

theorem ex_prop {i0 i1 : σ} (hi : i0 ≠ i1) (r y c0 c1 : ι → MvPowerSeries σ R)
    (h0 : X i0 = ∑ j : ι, c0 j * r j) (h1 : X i1 = ∑ j : ι, c1 j * r j)
    (h : ∀ i j : ι, r j * y i = r i * y j) : ∃ m : MvPowerSeries σ R, ∀ i : ι, y i = m * r i := by
  have key : ∀ (x : MvPowerSeries σ R) (c : ι → MvPowerSeries σ R), x = ∑ j : ι, c j * r j →
      ∀ i : ι, x * y i = r i * ∑ j : ι, c j * y j := by
    intro x c hx i
    rw [hx, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination c j * h i j
  obtain ⟨i, hri⟩ := ex_vec_ne r c0 h0
  have e : X i0 * (∑ j : ι, c1 j * y j) = X i1 * ∑ j : ι, c0 j * y j := by
    apply mul_left_cancel₀ hri
    linear_combination X i1 * key _ _ h0 i - X i0 * key _ _ h1 i
  obtain ⟨m, hm⟩ := ex_k1 hi e
  refine ⟨m, fun k => ?_⟩
  apply mul_left_cancel₀ (ex_X_ne_zero (R := R) i0)
  rw [key _ _ h0 k, hm]
  ring

omit [Fintype ι] in
theorem koszul_relations_mod_vector {i0 i1 i2 : σ} (h01n : i0 ≠ i1) (h02n : i0 ≠ i2) (h12n : i1 ≠ i2)
    (r b0 b1 b2 : ι → MvPowerSeries σ R) (c01 c02 c12 : MvPowerSeries σ R) (hr : ∃ j : ι, r j ≠ 0)
    (h01 : ∀ j : ι, X i0 * b1 j - X i1 * b0 j = c01 * r j)
    (h02 : ∀ j : ι, X i0 * b2 j - X i2 * b0 j = c02 * r j)
    (h12 : ∀ j : ι, X i1 * b2 j - X i2 * b1 j = c12 * r j) :
    ∃ (β : MvPowerSeries σ R) (m : ι → MvPowerSeries σ R), ∀ j : ι, b0 j - X i0 * m j = β * r j := by
  obtain ⟨j, hj⟩ := hr
  have h2 : X i2 * c01 = X i0 * (-c12) + X i1 * c02 := by
    apply mul_right_cancel₀ hj
    linear_combination X i1 * h02 j - X i0 * h12 j - X i2 * h01 j
  obtain ⟨α, β, h⟩ := ex_k2 h02n h12n h2
  have hd : ∀ k : ι, X i0 ∣ b0 k + β * r k := by
    intro k
    apply ex_k1 h01n (y := b1 k - α * r k)
    linear_combination h01 k + r k * h
  choose m hm using hd
  exact ⟨-β, m, fun k => by linear_combination hm k⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
