import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.RegularRepresentation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ci_dvd {h : ℕ} (a : ℤ_[p]) (y : padicIntMvPowerSeries p h) (hy : ∀ I, a ∣ coeff I y) : C a ∣ y := by
  choose c hc using hy
  exact ⟨c, MvPowerSeries.ext fun I => (hc I).trans (coeff_C_mul I c a).symm⟩

theorem up_det {h n : ℕ} (Fq : up_Q p h → Matrix (Fin n) (Fin n) (padicIntMvPowerSeries p h))
    (hF : ∀ q a b, Fq q a b ∈ up_Deg p h q) (v : ℕ) (y : padicIntMvPowerSeries p h) (hy : ¬ (p : padicIntMvPowerSeries p h) ∣ y)
    (hd : (∑ q, Fq q).det = (p : padicIntMvPowerSeries p h) ^ v * y) :
    ∃ w : padicIntMvPowerSeries p h, ¬ (p : padicIntMvPowerSeries p h) ∣ w ∧
      (Matrix.of fun x z : Fin n × up_Q p h => Fq (x.2 - z.2) x.1 z.1).det =
        (p : padicIntMvPowerSeries p h) ^ (v * Fintype.card (up_Q p h)) * w := by
  classical
  set N := v * Fintype.card (up_Q p h) with hN
  let k := ZMod (p ^ (N + 1))
  let cs : k →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero N)) (ZMod p)
  let red : powerSeriesModPrimePow p h (N + 1) →+* MvPowerSeries (Fin h) (ZMod p) := MvPowerSeries.map cs
  let rK := up_rK p h (N + 1)
  let Ψ := up_Psi p h (N + 1)
  have mc : ∀ x, up_mc p h (N + 1) x = MvPowerSeries.map AddMonoidAlgebra.singleZeroRingHom (rK x) := fun x => rfl
  have cc : ∀ q a b, ci_c k q (Ψ ((∑ q, Fq q) a b)) = rK (Fq q a b) := fun q a b => by
    have : ci_c k q (Ψ ((∑ q, Fq q) a b)) = ci_reg k (Ψ ((∑ q, Fq q) a b)) q 0 := by
      show _ = ci_c k (q - 0) _
      rw [sub_zero]
    rw [this, Matrix.sum_apply, map_sum, map_sum, Matrix.sum_apply, Finset.sum_eq_single q]
    · rw [show Ψ _ = _ from hF q a b (N + 1), mc]
      exact (ci_c_T k _ _ _).trans (if_pos (sub_zero q).symm)
    · intro q' _ hq
      rw [show Ψ _ = _ from hF q' a b (N + 1), mc]
      exact (ci_c_T k _ _ _).trans (if_neg (by rwa [sub_zero]))
    · simp
  have dG : ((∑ q, Fq q).map Ψ).det = (p : up_B p h (N + 1)) ^ v * Ψ y := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_mul, map_pow, map_natCast]
  have e1 : rK (Matrix.of fun x z : Fin n × up_Q p h => Fq (x.2 - z.2) x.1 z.1).det =
      (p : powerSeriesModPrimePow p h (N + 1)) ^ N * (ci_reg k (Ψ y)).det := by
    have := Matrix.det_det ((∑ q, Fq q).map Ψ) (ci_reg k)
    rw [dG, map_mul, map_pow, map_natCast, Matrix.det_mul, Matrix.det_pow, ← Matrix.diagonal_natCast,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm _ v] at this
    rw [this, RingHom.map_det]
    congr 1
    exact Matrix.ext fun x z => (cc _ _ _).symm
  have e2 : (p : powerSeriesModPrimePow p h (N + 1)) ^ v * (ci_aug k (Ψ y) - rK y) = 0 := by
    have h1 := congrArg (ci_aug k) dG
    have h2 := congrArg rK hd
    rw [map_mul, map_pow, map_natCast, RingHom.map_det] at h1 h2
    rw [mul_sub, ← h1, ← h2, sub_eq_zero]
    congr 1
    refine Matrix.ext fun a b => ?_
    show ci_aug k (Ψ ((∑ q, Fq q) a b)) = rK ((∑ q, Fq q) a b)
    rw [ci_aug_eq, Finset.sum_congr rfl fun q _ => cc q a b, Matrix.sum_apply, map_sum]
  have kill : ∀ a : powerSeriesModPrimePow p h (N + 1), (p : powerSeriesModPrimePow p h (N + 1)) ^ N * a = 0 → red a = 0 := fun a ha => by
    ext I
    have h1 := congrArg (coeff I) ha
    rw [← map_natCast (C : k →+* _), ← map_pow, coeff_C_mul, map_zero, ← ZMod.natCast_zmod_val (coeff I a),
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos N) (show p ^ N * p ∣ _ from h1)
    rw [coeff_map, map_zero, ← ZMod.natCast_zmod_val (coeff I a), map_natCast, ZMod.natCast_eq_zero_iff]
    exact h2
  have ry : red (rK y) ≠ 0 := fun h0 => hy (by
    rw [← map_natCast (C : ℤ_[p] →+* padicIntMvPowerSeries p h)]
    refine ci_dvd p _ y fun I => ?_
    have h1 : cs (PadicInt.toZModPow (N + 1) (coeff I y)) = 0 := congrArg (coeff I) h0
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => ((hu.map _).map cs).ne_zero h1)
  have e3 : red (ci_aug k (Ψ y)) = red (rK y) := by
    rw [← sub_eq_zero, ← map_sub]
    refine kill _ ?_
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right v (Fintype.card_pos (α := up_Q p h)))
    have e5 : (p : powerSeriesModPrimePow p h (N + 1)) ^ N = (p : powerSeriesModPrimePow p h (N + 1)) ^ t * (p : powerSeriesModPrimePow p h (N + 1)) ^ v := by
      rw [← pow_add]; exact congrArg _ ht
    rw [e5, mul_assoc]
    exact mul_eq_zero_of_right _ e2
  have : IsDomain (MvPowerSeries (Fin h) (ZMod p)) := NoZeroDivisors.to_isDomain _
  have : CharP (MvPowerSeries (Fin h) (ZMod p)) p := charP_of_injective_ringHom (C_injective (σ := Fin h)) p
  have e4 : red (ci_reg k (Ψ y)).det ≠ 0 := by
    rw [RingHom.map_det]
    exact ci_det _ p (fun q : up_Q p h => funext fun j => by simp) (fun q => red (ci_c k q (Ψ y)))
      (by rw [← map_sum, ← ci_aug_eq, e3]; exact ry)
  have sj : ∀ a : powerSeriesModPrimePow p h (N + 1), ∃ w, rK w = a := fun a =>
    ⟨fun I => ((coeff I a).val : ℤ_[p]), by
      ext I
      show PadicInt.toZModPow (N + 1) ((coeff I a).val : ℤ_[p]) = _
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  obtain ⟨w0, hw0⟩ := sj (ci_reg k (Ψ y)).det
  obtain ⟨t, ht⟩ := ci_dvd p ((p : ℤ_[p]) ^ (N + 1))
    ((Matrix.of fun x z : Fin n × up_Q p h => Fq (x.2 - z.2) x.1 z.1).det - (p : padicIntMvPowerSeries p h) ^ N * w0) fun I => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      have : rK ((Matrix.of fun x z : Fin n × up_Q p h => Fq (x.2 - z.2) x.1 z.1).det -
          (p : padicIntMvPowerSeries p h) ^ N * w0) = 0 := by rw [map_sub, e1, map_mul, map_pow, map_natCast, hw0, sub_self]
      exact congrArg (coeff I) this
  rw [map_pow, map_natCast] at ht
  refine ⟨w0 + p * t, fun ⟨s, hs⟩ => e4 ?_, by linear_combination ht⟩
  rw [← hw0, show w0 = p * (s - t) by linear_combination hs, map_mul, map_mul, map_natCast, map_natCast,
    CharP.cast_eq_zero, zero_mul]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
