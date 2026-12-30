import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFive.Part02
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.ShortPathIntegralLemmas
open PowerSeries
theorem rt {O : Type} [CommRing O] {f : O⟦X⟧} {y j : O} (u : 2 * y * j = 1) (e : y ^ 2 = constantCoeff f) : ∃ Y W : O⟦X⟧, Y ^ 2 = f ∧ constantCoeff Y = y ∧ 2 * Y * W = 1 := by
  have m : ∀ F : O⟦X⟧, F ∈ Ideal.span {X} ↔ constantCoeff F = 0 := fun F => Ideal.mem_span_singleton.trans X_dvd_iff
  obtain ⟨Y, a, b⟩ := (IsAdicComplete.henselianRing O⟦X⟧ (Ideal.span {X})).is_henselian (Polynomial.X ^ 2 - Polynomial.C f) (Polynomial.monic_X_pow_sub_C f two_ne_zero) (C y) ((m _).2 (by simp [e]))
    (IsUnit.map _ (isUnit_iff_constantCoeff.2 (IsUnit.of_mul_eq_one j (by simpa [map_ofNat, one_add_one_eq_two] using u))))
  replace b : constantCoeff Y = y := by simpa [sub_eq_zero] using (m _).1 b
  obtain ⟨W, w⟩ := (isUnit_iff_constantCoeff (φ := 2 * Y).2 (IsUnit.of_mul_eq_one j (by rwa [map_mul, b, map_ofNat]))).exists_right_inv
  exact ⟨Y, W, by simpa [sub_eq_zero] using a, b, w⟩
theorem pa_holds (l : ℕ) (K : Type) [NormedCommRing K] (c x y x₁ y₁ : K) (p : l.Prime) (l2 : l ≠ 2) (q : PathNormedRingCondition l K) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (u : ∃ j, ‖j‖ ≤ 1 ∧ y * j = 1) (n : ‖x₁ - x‖ < 1) (n' : ‖y₁ - y‖ < 1)
    (e : y ^ 2 = x * (x - 1) * (x - c)) (e₁ : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - c)) :
    ∃ α β : K, (∀ d ω ω₁, PathAdditiveMapCondition d → d c = 0 → d x = 2 * y * ω → d x₁ = 2 * y₁ * ω₁ → d α = ω₁ - ω ∧ d β = x₁ * ω₁ - x * ω) ∧ ∀ (K' : Type) [NormedCommRing K'] (ψ : K →+* K') (T : Subring K'), PathNormedRingCondition l K' → (∀ z, ‖ψ z‖ ≤ ‖z‖ ∧ ψ z ∈ T) → IsClosed (T : Set K') →
    ∀ t ∈ T, ∀ v ∈ T, ∀ i ∈ T, ‖i‖ ≤ 1 → (ψ x - t) * i = 1 → v ^ 2 = t * (t - 1) * (t - ψ c) → ∃ G ∈ T, ∀ d ω i₁, PathAdditiveMapCondition d → (∀ z, d (ψ z) = 0) → d t = 2 * v * ω → d v = (3 * t ^ 2 - 2 * (1 + ψ c) * t + ψ c) * ω → (ψ x₁ - t) * i₁ = 1 →
      ω * ((ψ y₁ + v) * i₁ - (ψ y + v) * i) + d G = ω * (ψ β - t * ψ α) := by
  obtain ⟨j, j1, j2⟩ := u
  obtain ⟨h, h1, h2⟩ := exists_norm_le_one_mul_eq_one_of_not_dvd q p fun o => l2 ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).1 o)
  have j3 : 2 * y * (h * j) = 1 := by rw [mul_mul_mul_comm, j2, mul_one]; exact_mod_cast h2
  obtain ⟨Y, W, y1, y2, y3, bY, bW⟩ : ∃ Y W : K⟦X⟧, Y * Y = (C x + X) * (C (x - 1) + X) * (C (x - c) + X) ∧ constantCoeff Y = y ∧ C 2 * Y * W = C 1 ∧ (∀ n, ‖coeff n Y‖ ≤ 1) ∧ Bd W := by
    obtain ⟨Y, W, a, b, w⟩ := rt (O := ob q) (f := (C ⟨x, hx⟩ + X) * (C (⟨x, hx⟩ - 1) + X) * (C (⟨x, hx⟩ - ⟨c, hc⟩) + X)) (y := ⟨y, hy⟩) (j := ⟨h, h1⟩ * ⟨j, j1⟩) (Subtype.ext j3) (Subtype.ext (by simpa using e))
    exact ⟨map (ob q).subtype Y, map (ob q).subtype W, by simpa [sq] using congrArg (map (ob q).subtype) a, congrArg Subtype.val b, by simpa [map_ofNat] using congrArg (map (ob q).subtype) w, fun n => (coeff n Y).2, 1, fun n => (coeff n W).2⟩
  obtain ⟨ξ, rfl⟩ : ∃ ξ, x₁ = x + ξ := ⟨_, (add_sub_cancel ..).symm⟩
  rw [add_sub_cancel_left] at n
  have bA : ∀ {K : Type} [NormedCommRing K] (a : K), Bd (C a + X) := fun a => b_add (b_C a) b_X
  have eA : ∀ a, ev ξ (C a + X) = a + ξ := fun a => by rw [(ev_r q n (b_C a) b_X).1, ev_C, ev_X]
  have b1 : Bd Y := ⟨1, bY⟩
  have eY : ev ξ Y = y₁ := by
    have := q.1.1
    have := q.1.2.1
    have a := congrArg (ev ξ) y1
    rw [(ev_r q n b1 b1).2, (ev_r q n (b_mul q (bA _) (bA _)) (bA _)).2, (ev_r q n (bA _) (bA _)).2, eA, eA, eA] at a
    have b : ‖ev ξ Y - y‖ < 1 := by
      rw [ev, (s_ev q n b1).of_norm.tsum_eq_zero_add, pow_zero, mul_one, coeff_zero_eq_constantCoeff, y2, add_sub_cancel_left]
      exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by rw [pow_succ, ← mul_assoc]; exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) ((ob q).mul_mem (bY _) ((ob q).pow_mem n.le k)))).trans_lt n
    obtain ⟨s, -, w⟩ := un q (a := ev ξ Y + y₁) (b := h * j) (by
      rw [show (ev ξ Y + y₁) * (h * j) - 1 = (ev ξ Y - y + (y₁ - y)) * (h * j) by linear_combination j3]
      exact ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) ((ob q).mul_mem h1 j1))).trans_lt ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt b n'))) ((ob q).mul_mem h1 j1)
    linear_combination s * (a - e₁) - (ev ξ Y - y₁) * w
  have eW := congrArg (ev ξ) y3
  rw [(ev_r q n (b_mul q (b_C _) b1) bW).2, (ev_r q n (b_C _) b1).2, ev_C, ev_C, eY] at eW
  have cW := congrArg constantCoeff y3
  have dY := congrArg (PowerSeries.derivative (R := K)) y1
  have dW := congrArg (PowerSeries.derivative (R := K)) y3
  simp only [Derivation.leibniz, smul_eq_mul, map_add, derivative_C, derivative_X] at dY dW
  simp only [map_mul, constantCoeff_C, y2] at cW
  refine ⟨pi ξ W, pi ξ ((C x + X) * W), fun d ω ω₁ D dc0 dx dx₁ => ?_, fun K' _ ψ T q' hψ cT t mt v mv i mi ni ei ev' => ?_⟩
  · have a := congrArg (dc d) y1
    have b := congrArg (dc d) y3
    have d1 : d 1 = 0 := by simpa using d_nat D 1
    simp only [coeffDerivation_mul₄ D, map_add, coeffDerivation_C₃, dc_X_eq_zero D, map_sub d, dc0, d1, show d 2 = 0 by simpa using d_nat D 2, sub_zero, map_zero] at a b
    simp only [map_one, map_ofNat] at y3 b dW
    have w : dc d W = C (d x) * d⁄dX W + C 0 * W := by
      have : dc d Y = C (d x) * d⁄dX Y := by linear_combination W * (a - C (d x) * dY) - (dc d Y - C (d x) * d⁄dX Y) * y3
      rw [this] at b
      rw [map_zero]
      linear_combination W * (b - C (d x) * dW) - (dc d W - C (d x) * d⁄dX W) * y3
    have k : ∀ F, Bd F → dc d F = C (d x) * d⁄dX F + C 0 * F → d (pi ξ F) = ev ξ F * d (x + ξ) - constantCoeff F * d x := fun F a b => by
      rw [d_pi q p n D a (b ▸ b_add (b_mul q (b_C _) (b_d q a)) (b_mul q (b_C _) a)), b, pi_l q p n (b_d q a) a, pi_d q p n a, map_add]; ring
    rw [k W bW w, k _ (b_mul q (bA x) bW) (by simp only [coeffDerivation_mul₄ D, w, map_add, coeffDerivation_C₃, dc_X_eq_zero D, Derivation.leibniz, smul_eq_mul, derivative_C, derivative_X, map_zero]; ring), (ev_r q n (bA _) bW).2, eA, dx, dx₁]
    simp only [map_mul, map_add, constantCoeff_C, constantCoeff_X]
    exact ⟨by linear_combination ω₁ * eW - ω * cW, by linear_combination (x + ξ) * ω₁ * eW - x * ω * cW⟩
  have := q.1.2.1
  have cψ : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun z => (hψ z).1.trans (one_mul _).ge
  have m := (hψ ξ).1.trans_lt n
  have bm : ∀ {F}, Bd F → Bd (map ψ F) := fun a => a.imp fun M u k => (hψ _).1.trans (u k)
  have nψ : ∀ k, ψ (nu K k) = nu K' k := fun k => (IsUnit.of_mul_eq_one _ (nu_s q' p k).1).mul_left_cancel (by rw [(nu_s q' p k).1, ← map_natCast ψ, ← map_mul, (nu_s q p k).1, map_one])
  have pψ : ∀ {F}, Bd F → ψ (pi ξ F) = pi (ψ ξ) (map ψ F) := fun a => ((s_pi q p n a).hasSum.map ψ cψ).tsum_eq.symm.trans (tsum_congr fun k => by simp [nψ])
  have eψ : ψ y₁ = ev (ψ ξ) (map ψ Y) := eY ▸ ((s_ev q n b1).of_norm.hasSum.map ψ cψ).tsum_eq.symm.trans (tsum_congr fun k => by simp)
  obtain ⟨I, i1, i2, i3, i4⟩ : ∃ I : K'⟦X⟧, (C (ψ x - t) + X) * I = C 1 ∧ Bd I ∧ constantCoeff I = i ∧ ∀ k, coeff k I ∈ T := ⟨mk fun k => (-i) ^ k * i, by
    ext k
    rw [add_mul, map_add, coeff_C_mul]
    cases k with
    | zero => simpa using ei
    | succ k => rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_succ_C]; linear_combination (-i) ^ (k + 1) * ei,
    ⟨1, fun k => by rw [coeff_mk]; exact (ob q').mul_mem ((ob q').pow_mem ((ob q').neg_mem ni) k) ni⟩, by simp [← coeff_zero_eq_constantCoeff_apply], fun k => by rw [coeff_mk]; exact mul_mem (pow_mem (neg_mem mi) k) mi⟩
  have tm : ∀ {F G : K'⟦X⟧}, (∀ k, coeff k F ∈ T) → (∀ k, coeff k G ∈ T) → ∀ k, coeff k (F * G) ∈ T := fun a b k => by rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _)
  have bg := b_mul q' (b_add (bm b1) (b_C v)) i2
  refine ⟨pi (ψ ξ) ((map ψ Y + C v) * I * map ψ W), cT.mem_of_tendsto (s_pi q' p m (b_mul q' bg (bm bW))).hasSum (.of_forall fun s => sum_mem fun k _ => mul_mem (tm (tm (fun k => by
    rw [map_add, coeff_C]; exact add_mem (hψ _).2 (by split_ifs; exacts [mv, zero_mem _])) i4) (fun k => (hψ _).2) k) (mul_mem (nψ k ▸ (hψ _).2) (pow_mem (hψ _).2 _))), fun d ω i₁ D d0 dt dv e1 => ?_⟩
  have z : ∀ F, dc d (map ψ F) = 0 := fun F => by ext k; simp [dc, d0]
  have a := congrArg (dc d) i1
  have b := congrArg (PowerSeries.derivative (R := K')) i1
  have f1 := congrArg (map ψ) y1
  have f3 := congrArg (map ψ) y3
  have f4 := congrArg (C (R := K')) ev'
  simp only [map_mul, map_add, map_C, map_X] at f1 f3
  have f2 := congrArg (PowerSeries.derivative (R := K')) f1
  have eI := congrArg (ev (ψ ξ)) i1
  rw [(ev_r q' m (bA _) i2).2, (ev_r q' m (b_C _) b_X).1, ev_C, ev_C, ev_X] at eI
  simp only [Derivation.leibniz, smul_eq_mul, map_add, derivative_C, derivative_X] at b f2
  simp only [coeffDerivation_mul₄ D, map_add, coeffDerivation_C₃, dc_X_eq_zero D, map_sub d, d0, dt, show d 1 = 0 by simpa using d_nat D 1] at a
  have key : dc d ((map ψ Y + C v) * I * map ψ W) = C ω * (C 1 * map ψ ((C x + X) * W) + C (-t) * map ψ W) + C (-ω) * d⁄dX ((map ψ Y + C v) * I) := by
    simp only [coeffDerivation_mul₄ D, map_add, coeffDerivation_C₃, z, dv, Derivation.leibniz, smul_eq_mul, derivative_C]
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_zero, map_ofNat, map_C, map_X] at a b f1 f2 f3 f4 i1 ⊢
    have a' : dc d I = 2 * C v * C ω * I ^ 2 := by linear_combination I * a - dc d I * i1
    have b' : d⁄dX I = -I ^ 2 := by linear_combination I * b - d⁄dX I * i1
    rw [a', b']
    clear a b a' b'
    generalize d⁄dX (map ψ Y) = Y' at f2 ⊢
    generalize map ψ Y = Y, map ψ W = W, C (ψ x) = x, C (ψ c) = c, C t = t, C v = v, C ω = ω, (X : K'⟦X⟧) = Z at f1 f2 f3 f4 i1 ⊢
    linear_combination ω * W * I * f2 - ω * (I * Y' - (Y + v) * I ^ 2) * f3 - 2 * ω * W * I ^ 2 * (f1 - f4) + ω * W * ((x - t + Z) * ((x - t + Z) * I + 1) - I * (3 * t ^ 2 + 3 * (x + Z) ^ 2 - 2 * (1 + c) * (t + x + Z) + 2 * c)) * i1
  have b2 := bm (b_mul q (bA x) bW)
  have b3 := b_add (b_mul q' (b_C 1) b2) (b_mul q' (b_C (-t)) (bm bW))
  rw [d_pi q' p m D (b_mul q' bg (bm bW)) (key ▸ b_add (b_mul q' (b_C _) b3) (b_mul q' (b_C _) (b_d q' bg))), key, pi_l q' p m b3 (b_d q' bg), pi_l q' p m b2 (bm bW), pi_d q' p m bg, d0, pψ bW, pψ (b_mul q (bA x) bW),
    (ev_r q' m (b_add (bm b1) (b_C v)) i2).2, (ev_r q' m (bm b1) (b_C v)).1, ev_C, ← eψ, map_mul constantCoeff, map_add constantCoeff, i3, constantCoeff_C, show constantCoeff (map ψ Y) = ψ y from congrArg ψ y2,
    show ev (ψ ξ) I = i₁ by rw [map_add] at e1; linear_combination i₁ * eI - ev (ψ ξ) I * e1]
  ring
end ProPGrothendieck.ProPGrothendieckLemmas.ShortPathIntegralLemmas
