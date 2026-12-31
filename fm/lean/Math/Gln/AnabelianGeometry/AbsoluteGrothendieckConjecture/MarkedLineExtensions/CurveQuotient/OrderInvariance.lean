import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.PlaceRestriction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ord_placeComapRingEquiv (ψ : F ≃+* F) (hψ : ∀ s : k, ψ (algebraMap k F s) ∈ Set.range (algebraMap k F))
    (P : Place k F) (z : F) : ord (placeComapRingEquiv₂ ψ hψ P) z = ord P (ψ z) := by
  set Q := placeComapRingEquiv₂ ψ hψ P
  obtain ⟨π, hπ⟩ := exists_isUnif_thm Q
  have hπ1 : ord Q π = 1 := ord_unif Q hπ
  have hπ0 : π ≠ 0 := hπ.1
  have key : ∀ x : F, x ≠ 0 → ord P (ψ x) = ord Q x * ord P (ψ π) := fun x hx => by
    set n := ord Q x
    have hy0 : x * π ^ (-n) ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hπ0)
    have hy : ord Q (x * π ^ (-n)) = 0 := by
      rw [ord_mul Q hx (zpow_ne_zero _ hπ0), ord_zpow, hπ1]; ring
    have h1 : 0 ≤ ord P (ψ (x * π ^ (-n))) := (mem_iff_ord P _).1 ((mem_iff_ord Q _).2 hy.ge)
    have h2 : 0 ≤ ord P (ψ (x * π ^ (-n)))⁻¹ := by
      have := (mem_iff_ord Q (x * π ^ (-n))⁻¹).2 (by rw [ord_inv, hy]; simp)
      have h3 : 0 ≤ ord P (ψ ((x * π ^ (-n))⁻¹)) := (mem_iff_ord P _).1 this
      rwa [map_inv₀] at h3
    rw [ord_inv] at h2
    have hx' : ψ x ≠ 0 := by simpa using hx
    have hp' : ψ π ^ (-n) ≠ 0 := zpow_ne_zero _ (by simpa using hπ0)
    rw [map_mul, map_zpow₀, ord_mul P hx' hp', ord_zpow] at h1 h2
    linarith
  obtain ⟨w, hw⟩ := exists_isUnif_thm P
  have hw1 := key (ψ.symm w) (by simpa using hw.1)
  rw [RingEquiv.apply_symm_apply, ord_unif P hw] at hw1
  have hc0 : 0 ≤ ord P (ψ π) := (mem_iff_ord P _).1 ((mem_iff_ord Q π).2 (by rw [hπ1]; norm_num))
  have hc : ord P (ψ π) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (u := ord P (ψ π)) (by rw [mul_comm]; exact hw1.symm) with h | h
    · exact h
    · omega
  by_cases hz : z = 0
  · rw [hz, map_zero, ord_zero, ord_zero]
  · rw [key z hz, hc, mul_one]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
