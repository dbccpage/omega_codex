import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.RankBound
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace DualSystemBaseCase
section S
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem vp_nsmul_point (hE2 : E2) [IsAlgClosed κ] (hF : IsFunField κ F) {a : κ} (ha : IsLegendreParameter a) (w : PtL a F) (n : ℕ)
    (W : HPlace κ F) : vp a (n • w) W = n • vp a w W := by
  rw [← (hE2 κ F a hF ha (n • w)).1 W, ← (hE2 κ F a hF ha w).1 W]
  exact DFunLike.congr_fun (map_nsmul (ConstantExtensionPoints.pushforwardHom₂ hE2 a hF ha) n w) _

theorem exists_nsmul_vp_eq_zero_on_finset [CharP κ l] (hl : l.Prime) (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hE2 : E2) [IsAlgClosed κ] (hF : IsFunField κ F)
    {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (w : PtL a F) (T0 : Finset (HPlace κ F)) :
    ∃ n : ℕ, 0 < n ∧ ∀ W ∈ T0, vp a (n • w) W = 0 := by
  choose n hn0 hn using fun W : HPlace κ F => torsion_exists_nsmul_eq_zero_of_supersingular hl hFb hS (vp a w W)
  refine ⟨∏ W ∈ T0, n W, Finset.prod_pos (fun W _ => hn0 W), fun W hW => ?_⟩
  rw [vp_nsmul_point hE2 hF hS.1]
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem n hW
  rw [hq, mul_comm, mul_smul, hn W, smul_zero]

theorem not_mem_place_of_vp_eq_zero [IsAlgClosed κ] (hF : IsFunField κ F) {a : κ} (ha : IsLegendreParameter a) {x y : F}
    (h : (LegendreAffineCurve (algebraMap κ F a)).Nonsingular x y) (W : HPlace κ F) (hv : vp a (.some x y h : PtL a F) W = 0) : x ∉ W.1 := by
  intro hx
  have heq : y ^ 2 = x * (x - 1) * (x - algebraMap κ F a) := LtL_T0_A.eqn_of_co ⟨h, rfl⟩
  have hy : y ∈ W.1 := by
    have h2 : y ^ 2 ∈ W.1 := by
      rw [heq]; exact W.1.mul_mem _ _ (W.1.mul_mem _ _ hx (W.1.sub_mem hx W.1.one_mem))
        (W.1.sub_mem hx (W.2.1 a))
    rw [← W.1.valuation_le_one_iff] at h2 ⊢
    rw [map_pow] at h2
    by_contra hc; push Not at hc
    exact absurd h2 (not_le.mpr (one_lt_pow₀ hc two_ne_zero))
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF W hx
  obtain ⟨d, hd⟩ := ZeroSetFiniteness.val_ex hF W hy
  have h1 := LtL_T0_A.val_pow W hd 2
  have h2 : Val W (x * (x - 1) * (x - algebraMap κ F a)) (c * (c - 1) * (c - a)) :=
    LtL_T0_A.val_mul W (LtL_T0_A.val_mul W hc (by simpa using LtL_T0_A.val_sub W hc (LtL_T0_A.val_const W 1)))
      (LtL_T0_A.val_sub W hc (LtL_T0_A.val_const W a))
  rw [← heq] at h2
  have he := LtL_T0_A.val_uniq W h1 h2
  have hn := LtL_T0_A.legendre_nonsingular_of_equation ha he
  rw [ConstantExtensionPoints.pointValue_eq_some _ W ⟨h, rfl⟩ hc hd hn] at hv
  exact Point.some_ne_zero hn hv


omit [Algebra κ F] in
theorem exists_point_some_eq_of_coords_eq {b x y x' y' : F} (hh : (LegendreAffineCurve b).Nonsingular x y) (ex : x = x') (ey : y = y') :
    ∃ h' : (LegendreAffineCurve b).Nonsingular x' y', (Point.some x y hh : Pt b) = Point.some x' y' h' := by
  subst ex ey; exact ⟨hh, rfl⟩

omit [Algebra κ F] in
theorem point_add_origin_two_torsion {b X Y : F} (h : (LegendreAffineCurve b).Nonsingular X Y) (h0 : (LegendreAffineCurve b).Nonsingular 0 0) (hX : X ≠ 0) :
    ∃ h', (Point.some X Y h : Pt b) + Point.some 0 0 h0 = Point.some (b / X) (-b * Y / X ^ 2) h' := by
  have heq : Y ^ 2 = X * (X - 1) * (X - b) := LtL_T0_A.eqn_of_co ⟨h, rfl⟩
  rw [Point.add_some (by intro hc; exact hX hc.1)]
  have hs : (LegendreAffineCurve b).slope X 0 Y 0 = Y / X := by rw [slope_of_X_ne hX, sub_zero, sub_zero]
  apply exists_point_some_eq_of_coords_eq
  · simp only [WeierstrassCurve.Affine.addX]
    simp only [hs]
    simp only [LegendreAffineCurve]
    field_simp
    linear_combination heq
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX]
    simp only [hs]
    simp only [LegendreAffineCurve]
    field_simp
    linear_combination (-1 : F) * Y * heq

theorem val_translated_coords_zero_of_pole (W : HPlace κ F) {b : κ} (hb : b ≠ 0) {x y : F} (heq : y ^ 2 = x * (x - 1) * (x - algebraMap κ F b))
    (hx : x ∉ W.1) : Val W (algebraMap κ F b / x) 0 ∧ Val W (-(algebraMap κ F b) * y / x ^ 2) 0 := by
  have hvx : 1 < W.1.valuation x := by
    by_contra hc; push Not at hc; exact hx ((W.1.valuation_le_one_iff x).mp hc)
  have hx0 : x ≠ 0 := fun e => hx (e ▸ W.1.zero_mem)
  have hvb := ConstantExtensionPoints.valuation_const_eq_one₃ W hb
  have hvx0 : W.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  refine ⟨?_, ?_⟩
  · show W.1.valuation (_ - algebraMap κ F 0) < 1
    rw [map_zero, sub_zero, map_div₀, hvb, one_div]
    exact inv_lt_one_of_one_lt₀ hvx
  · show W.1.valuation (_ - algebraMap κ F 0) < 1
    rw [map_zero, sub_zero]
    have h1 : W.1.valuation (x - 1) = W.1.valuation x :=
      Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact hvx)
    have h2 : W.1.valuation (x - algebraMap κ F b) = W.1.valuation x :=
      Valuation.map_sub_eq_of_lt_left _ (by rw [hvb]; exact hvx)
    have hy2 : W.1.valuation y ^ 2 = W.1.valuation x ^ 3 := by
      rw [← map_pow, heq, map_mul, map_mul, h1, h2]; exact (pow_three' _).symm
    have hsq : (W.1.valuation (-(algebraMap κ F b) * y / x ^ 2)) ^ 2 * W.1.valuation x = 1 := by
      rw [map_div₀, map_mul, Valuation.map_neg, hvb, one_mul, map_pow, div_pow, hy2]
      field_simp
    by_contra hc; push Not at hc
    have : 1 < (W.1.valuation (-(algebraMap κ F b) * y / x ^ 2)) ^ 2 * W.1.valuation x :=
      one_lt_mul_of_le_of_lt (one_le_pow₀ hc) hvx
    rw [hsq] at this; exact lt_irrefl _ this


theorem pow_pow_two_mul_eq_self {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (m : ℕ) : a ^ l ^ (2 * m) = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_mul, ih, hS.2.1]

theorem exists_point_with_pow_coords_vanishing (hE2 : E2) (hE3 : E3) (hEQ : JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer) [IsAlgClosed κ] [CharP κ l] (hl : l.Prime)
    (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hF : IsFunField κ F) {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (T0 : Finset (HPlace κ F)) (m : ℕ)
    (w : PtL a F) (hw : IsNonconstantPoint a w) :
    ∃ (w' : PtL a F) (c : ℤ), IsNonconstantPoint a w' ∧ (∃ x y : F, HasAffineCoordinates₂ w' (x ^ l ^ m) (y ^ l ^ m) ∧ ∀ W ∈ T0, Val W x 0 ∧ Val W y 0) ∧
      ∀ y ∈ P0 κ F, pu a w' y = c • pu a w y := by
  have ha : IsLegendreParameter a := hS.1
  obtain ⟨N', hN'0, hN'⟩ := exists_nsmul_vp_eq_zero_on_finset hl hFb hE2 hF hS w T0
  let puH := ConstantExtensionPoints.pushforwardHom₂ hE2 a hF ha
  have hz0 : (LegendreAffineCurve a).Nonsingular 0 0 := LtL_T0_A.legendre_nonsingular_of_equation ha (by ring)
  obtain ⟨Z, hZ⟩ : ∃ Z : PtL a F, Z = ct a (Point.some 0 0 hz0) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : PtL a F, w' = (((ε : ℤ) * l) ^ m) • (N' • w) + Z := ⟨_, rfl⟩
  have hZc : ∀ y ∈ P0 κ F, pu a Z y = 0 := (hE2 κ F a hF ha Z).2.2.mp (fun h => h ⟨_, hZ.symm⟩)
  have hpu : ∀ y ∈ P0 κ F, pu a w' y = (((ε : ℤ) * l) ^ m * N') • pu a w y := by
    intro y hy
    show puH w' y = _
    rw [hw', map_add, map_zsmul, map_nsmul, AddMonoidHom.add_apply, show puH Z y = pu a Z y from rfl, hZc y hy, add_zero]
    show ((ε : ℤ) * l) ^ m • (N' • pu a w y) = _
    rw [mul_smul, natCast_zsmul]
  have hg0 : ((ε : ℤ) * l) ^ m ≠ 0 := pow_ne_zero _ (mul_ne_zero ε.ne_zero (by exact_mod_cast hl.ne_zero))
  have hnc : IsNonconstantPoint a w' := by
    intro hc
    have h0 : ∀ y ∈ P0 κ F, pu a w' y = 0 := (hE2 κ F a hF ha w').2.2.mp (fun h => h hc)
    obtain ⟨d, hd0, hdd⟩ := (hE3 κ F a hF ha w hw).2.2.1
    have hall : ∀ P : Pt a, ((((ε : ℤ) * l) ^ m * N') * d) • P = 0 := by
      intro P
      have := h0 _ (hdd P).1
      rw [hpu _ (hdd P).1, (hdd P).2, ← natCast_zsmul, smul_smul] at this
      exact this
    obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (((((ε : ℤ) * l) ^ m * N') * d).natAbs + l + 1)
    have : Fact p.Prime := ⟨hpp⟩
    have hpk : (p : κ) ≠ 0 := by
      intro h; rw [CharP.cast_eq_zero_iff κ l] at h
      have := (Nat.prime_dvd_prime_iff_eq hl hpp).mp h
      omega
    obtain ⟨eQ, heQ⟩ := hEQ p κ a hFb hpk ha
    have h1 := (zsmul_inv_pow_eq_zero_iff_dvd p eQ heQ 1 _).mp (hall _)
    have hne : (((ε : ℤ) * l) ^ m * N') * d ≠ 0 :=
      mul_ne_zero (mul_ne_zero hg0 (by exact_mod_cast hN'0.ne')) (by exact_mod_cast hd0.ne')
    have h2 : p ∣ ((((ε : ℤ) * l) ^ m * N') * d).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h1; simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h2
    omega
  have hQ0 : N' • w ≠ 0 := by
    intro h0; apply hnc; refine ⟨Point.some 0 0 hz0, ?_⟩; rw [hw', h0, smul_zero, zero_add, hZ]
  obtain ⟨x, y, h, hQe⟩ : ∃ x y h, N' • w = (Point.some x y h : PtL a F) := by
    rcases hq : N' • w with _ | ⟨x, y, h⟩
    · exact absurd hq hQ0
    · exact ⟨x, y, h, rfl⟩
  obtain ⟨h', hQ'⟩ := co_pow_smul_frobenius_iterate hS (L := F) (N' • w) ⟨h, hQe⟩ m
  have hz0F : (LegendreAffineCurve (algebraMap κ F a)).Nonsingular 0 0 := LtL_T0_A.legendre_nonsingular_of_equation (LtL_T0_A.admissible_parameter_algebraMap ha) (by ring)
  have hZe : Z = Point.some 0 0 hz0F := by
    obtain ⟨k1, e1⟩ := ConstantExtensionPoints.constPoint_some (L := F) hz0
    obtain ⟨k2, e2⟩ := exists_point_some_eq_of_coords_eq k1 (map_zero (algebraMap κ F)) (map_zero (algebraMap κ F))
    rw [hZ, e1, e2]
  have hl2 : l ≠ 2 := by
    intro e; apply ha.1; have := CharP.cast_eq_zero κ l; rw [e] at this; exact_mod_cast this
  have hodd : Odd (l ^ (2 * m)) := Odd.pow (hl.odd_of_ne_two hl2)
  have hX : x ^ l ^ (2 * m) ≠ 0 := by
    intro hX0
    have heqQ := LtL_T0_A.eqn_of_co ⟨h', hQ'⟩
    rw [hX0] at heqQ
    have hY0 : y ^ l ^ (2 * m) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by simpa using heqQ)
    apply hnc
    refine ⟨Point.some 0 0 hz0 + Point.some 0 0 hz0, ?_⟩
    obtain ⟨k3, e3⟩ := exists_point_some_eq_of_coords_eq h' hX0 hY0
    rw [ct_add₂, ← hZ, hw', hQ', e3, hZe]
  have haK : a ^ l ^ (2 * m) = a := pow_pow_two_mul_eq_self hS m
  have haF : (algebraMap κ F a) ^ l ^ (2 * m) = algebraMap κ F a := by rw [← map_pow, haK]
  obtain ⟨h3, e3⟩ := point_add_origin_two_torsion h' hz0F hX
  have hw'e : w' = Point.some _ _ h3 := by rw [hw', hQ', hZe, e3]
  have hsq : ∀ z : F, (z ^ l ^ m) ^ l ^ m = z ^ l ^ (2 * m) := fun z => by rw [← pow_mul, ← pow_add, ← two_mul]
  have ex : algebraMap κ F a / x ^ l ^ (2 * m) = ((algebraMap κ F a / x) ^ l ^ m) ^ l ^ m := by
    rw [hsq, div_pow, haF]
  have ey : -algebraMap κ F a * y ^ l ^ (2 * m) / (x ^ l ^ (2 * m)) ^ 2 = ((-algebraMap κ F a * y / x ^ 2) ^ l ^ m) ^ l ^ m := by
    rw [hsq, div_pow, mul_pow, Odd.neg_pow hodd, haF]; ring
  refine ⟨w', ((ε : ℤ) * l) ^ m * N', hnc, ⟨(algebraMap κ F a / x) ^ l ^ m, (-algebraMap κ F a * y / x ^ 2) ^ l ^ m, ?_, ?_⟩, hpu⟩
  · obtain ⟨h4, e4⟩ := exists_point_some_eq_of_coords_eq h3 ex ey
    exact ⟨h4, hw'e.trans e4⟩
  · intro W hW
    have hv := hN' W hW
    rw [hQe] at hv
    have hxW := not_mem_place_of_vp_eq_zero hF ha h W hv
    obtain ⟨s1, s2⟩ := val_translated_coords_zero_of_pole W ha.2.1 (LtL_T0_A.eqn_of_co ⟨h, rfl⟩) hxW
    have hpz : ∀ z : F, Val W z 0 → Val W (z ^ l ^ m) 0 := fun z hz => by
      have := LtL_T0_A.val_pow W hz (l ^ m); rwa [zero_pow (pow_ne_zero _ hl.ne_zero)] at this
    exact ⟨hpz _ s1, hpz _ s2⟩

end S
end DualSystemBaseCase
end PadicSections.G.LocalCurveModels
