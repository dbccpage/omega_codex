import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.SupportOnMultiples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.TopComponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.ShiftPolynomials

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P
theorem gaugeMinors_of_hypothesis (wy : LocallyFiniteLineConnections) : GaugeMinorsStatement := by
  intro k _ _ _ κ _ r κ0 Ω _ _ j μ B m ν A n u jX tb tr inj eq
  obtain ⟨o, c, B', eB', tri, tm, bw⟩ := tb
  have dB (a b : Fin r) : B' a b = (if o a = o b then B a b else 0) - if a = b then C (Polynomial.C (C (c (o a)) * X)) else 0 := by
    rw [eB', Matrix.sub_apply, of_apply, diagonal_apply]
  have hb (a b : Fin r) (w : B' a b ≠ 0) : o a = o b := by_contra fun q => w (by rw [dB, if_neg q, if_neg fun e : a = b => q (congrArg o e), sub_zero])
  obtain ⟨Bt, g, h, c', o', eBt, hw, gh, hg, ge, lb⟩ := exists_polynomial_diagonalizing_gauge wy κ0 μ B' o hb tm bw
  obtain ⟨I₁, n1⟩ := exists_minor_ne_zero_of_injective u inj
  have js : j (C κ * X) = algebraMap k Ω κ * j X := by rw [map_mul]; exact congrArg (· * _) (j.commutes κ)
  have M := minor_derivation_equation (algebraMap k Ω (2 * κ)) (fun a => algebraMap k Ω (μ a)) (fun b => algebraMap k Ω (ν b)) (j (C κ * X) • B.map (mp j.toRingHom)) n u (fun a b => by rw [← map_sub]; exact eq a b)
  obtain ⟨v, ⟨I₀, v0⟩, vv, ev⟩ := exists_top_component_solution o (j (C κ * X) • B.map (mp j.toRingHom)) (j (C κ * X) • B'.map (mp j.toRingHom)) (fun a => C (Polynomial.C (algebraMap k Ω (κ * c (o a)) * j X ^ 2)))
    (fun a b l => by rw [Matrix.smul_apply, map_apply, tri a b l, map_zero, smul_zero])
    (fun a b l => by
      have q : B a b = B' a b + if a = b then C (Polynomial.C (C (c (o a)) * X)) else 0 := by rw [dB, if_pos l, sub_add_cancel]
      rw [Matrix.smul_apply, Matrix.smul_apply, map_apply, map_apply, q, map_add, smul_add]
      congr 1
      split_ifs
      · rw [smul_eq_C_C_mul, js]
        simp only [mp, PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_mul]
        congr 2
        rw [show j.toRingHom (C (c (o a)) * X) = algebraMap k Ω (c (o a)) * j X by rw [map_mul]; exact congrArg (· * _) (j.commutes _), map_mul]
        ring
      · rw [map_zero, smul_zero])
    (fun a b l => by rw [Matrix.smul_apply, map_apply, not_not.1 (mt (hb a b) l), map_zero, smul_zero])
    (fun I f => X * (WeightedDerivative (algebraMap k Ω (2 * κ)) f + (∑ a, algebraMap k Ω (μ (I a)) - ∑ b, algebraMap k Ω (ν b)) • f))
    (fun I => by rw [show WeightedDerivative (algebraMap k Ω (2 * κ)) (0 : PolynomialPowerSeries Ω) = 0 from (derivationAddHom _).map_zero, smul_zero, add_zero, mul_zero]) n.trace (fun I => (u.submatrix I id).det) I₁ n1 M
  have sys := placedSeries_shift_system j κ0 μ (∑ b, ν b) Bt hw (fun I => κ * ∑ a, c (o (I a)) - A) v fun I => by
    have t1 : ∑ a, ∑ b, (j (C κ * X) • B'.map (mp j.toRingHom)) (I a) b * v (Function.update I a b) = ∑ a, ∑ b, (j (C κ * X) • mp j.toRingHom (mgX (Bt (I a) b))) * v (Function.update I a b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, map_apply, congrFun (congrFun eBt (I a)) b, map_apply]
    have t2 : ∑ a, (C (Polynomial.C (algebraMap k Ω (κ * c (o (I a))) * j X ^ 2)) : PolynomialPowerSeries Ω) - C (Polynomial.C (A • j X ^ 2)) = C (Polynomial.C (algebraMap k Ω (κ * ∑ a, c (o (I a)) - A) * j X ^ 2)) := by
      simp only [← map_sum, ← map_sub]
      exact congrArg (fun z => (C (Polynomial.C z) : PolynomialPowerSeries Ω)) (by
        rw [map_sub, map_mul, map_sum, Algebra.smul_def, sub_mul, Finset.mul_sum, Finset.sum_mul]
        exact congrArg (· - _) (Finset.sum_congr rfl fun a _ => by rw [map_mul]))
    have := ev I
    rw [tr, t1, t2] at this
    rw [map_sub, map_sum, map_sum]
    exact this
  have S := gauge_solution_supported_on_multiples κ (j X) gh hg ge (fun I => κ * ∑ a, c (o (I a)) - A) (fun J => κ * ∑ a, c (o' (J a)) - A)
    (fun I J w => by
      have q (a : Fin m) : o (I a) = o' (J a) := lb _ _ (Finset.prod_ne_zero_iff.1 w a (Finset.mem_univ a))
      simp only [q])
    (fun I ξ => placedSeries κ (v I) (ξ - (∑ a, μ (I a) - ∑ b, ν b))) (fun I => placedSeries_translate_mem_boundedBelow κ0 _ _) sys I₀
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, coeff j₀ (v I₀) ≠ 0 := by_contra fun q => v0 (PowerSeries.ext fun j₀ => by rw [map_zero]; exact not_not.1 fun w => q ⟨j₀, w⟩)
  obtain ⟨s, es⟩ := S (∑ a, μ (I₀ a) - ∑ b, ν b + 2 * κ * j₀) (by
    show placedSeries κ (v I₀) (∑ a, μ (I₀ a) - ∑ b, ν b + 2 * κ * j₀ - (∑ a, μ (I₀ a) - ∑ b, ν b)) ≠ 0
    rwa [add_sub_cancel_left, placedSeries_apply_multiple κ0])
  exact ⟨I₀, 2 * j₀ + s, vv I₀ v0 ▸ v0, by push_cast; linear_combination -es⟩
end ProPGrothendieck.SO.A.U
