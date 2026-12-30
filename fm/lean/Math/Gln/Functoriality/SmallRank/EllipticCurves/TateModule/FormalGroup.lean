import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical
noncomputable section
namespace EllipticTateModule.WeierstrassFormalGroup
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {W : WeierstrassCurve K}

lemma fgStrict (hv : IsIntegralUnitDiscriminant v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q)
    (h : v (xc Q)⁻¹ < v (xc P)⁻¹) : v (xc (P + Q))⁻¹ = v (xc P)⁻¹ := by
  have hr := (E1_u v hP).1
  obtain ⟨-, -, hD, -⟩ := core v hv hP hQ hr le_rfl h.le
  obtain ⟨-, -, l1, l2⟩ := fgAdd v hv hP hQ hr le_rfl h.le
  have hab := congrArg v hD
  have hd : v ((xc P)⁻¹ - (xc Q)⁻¹) = v (xc P)⁻¹ := by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left v (by rwa [Valuation.map_neg])]
  rw [map_mul, vAf v hv hr le_rfl h.le, one_mul, map_mul, map_pow, hd, sq] at hab
  have hr0 : 0 < v (xc P)⁻¹ := zero_le.trans_lt h
  refine le_antisymm l1 (not_lt.1 fun hlt => ?_)
  have := (mul_le_mul' le_rfl l2).trans_lt (mul_lt_mul_of_pos_right hlt hr0)
  rw [hab] at this
  exact lt_irrefl _ this

def G (P : Pt W) (n : ℕ) : Prop := E1 v (n • P) ∧ v (xc (n • P))⁻¹ ≤ v (xc P)⁻¹ ∧
  v ((xc (n • P))⁻¹ - (n : K) ^ 2 * (xc P)⁻¹) ≤ v (xc P)⁻¹ ^ 2

lemma G_step (hv : IsIntegralUnitDiscriminant v W) {P : Pt W} (hP : E1 v P) {n : ℕ} (h0 : G v P n) (h1 : G v P (n + 1)) :
    G v P (n + 2) := by
  obtain ⟨-, -, d0⟩ := h0
  obtain ⟨e1, l1, d1⟩ := h1
  have hr := (E1_u v hP).1
  have hs : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n + 1)).symm
  have hd : (n + 1) • P - P = n • P := by rw [succ_nsmul, add_sub_cancel_right]
  obtain ⟨E, -, L, -⟩ := fgAdd v hv e1 hP hr l1 le_rfl
  obtain ⟨-, -, -, hB⟩ := core v hv e1 hP hr l1 le_rfl
  have hA := vAf v hv hr l1 le_rfl
  obtain ⟨eA, eB⟩ := valuation_formal_addition_estimates v hv hr.le l1 le_rfl
  rw [hs] at E L hB
  rw [hd] at hB
  refine ⟨E, L, ?_⟩
  generalize (xc ((n + 2) • P))⁻¹ = a at *
  generalize (xc (n • P))⁻¹ = b at *
  generalize (xc ((n + 1) • P))⁻¹ = c at *
  generalize (xc P)⁻¹ = u at *
  generalize AdditionPolynomialA W c u = A at *
  generalize WeierstrassAdditionMiddleCoeff W c u = B at *
  have h2 : v (2 * (c + u)) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul' (v2 v) ((v.map_add_le l1 le_rfl).trans hr.le)).trans_eq (one_mul _)
  have he : v (a + b - 2 * (c + u)) ≤ v u ^ 2 := by
    have h := congrArg v (show A * (a + b - 2 * (c + u)) = (B - 2 * (c + u)) - (A - 1) * (2 * (c + u)) by
      linear_combination hB)
    rw [map_mul, hA, one_mul] at h
    rw [h]
    refine v.map_sub_le eB ?_
    rw [map_mul]
    exact (mul_le_mul' eA h2).trans_eq (mul_one _)
  rw [show a - ((n + 2 : ℕ) : K) ^ 2 * u = (a + b - 2 * (c + u)) - (b - (n : K) ^ 2 * u) +
      2 * (c - ((n + 1 : ℕ) : K) ^ 2 * u) by push_cast; ring]
  refine v.map_add_le (v.map_sub_le he d0) ?_
  rw [map_mul]
  exact (mul_le_mul' (v2 v) d1).trans_eq (one_mul _)

lemma allG (hv : IsIntegralUnitDiscriminant v W) {P : Pt W} (hP : E1 v P) (n : ℕ) : G v P n ∧ G v P (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨.inl (zero_smul _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [xCoord_zero]
    · simp [xCoord_zero]
    · simpa using hP
    · simp
    · simp
  | succ n ih => exact ⟨ih.2, G_step v hv hP ih.1 ih.2⟩

lemma valuation_inv_xc_nsmul (hv : IsIntegralUnitDiscriminant v W) {P : Pt W} (hP : E1 v P) (n : ℕ) (hn : v (n : K) = 1) :
    v (xc (n • P))⁻¹ = v (xc P)⁻¹ := by
  obtain ⟨-, l, d⟩ := (allG v hv hP n).1
  have hr := (E1_u v hP).1
  rcases eq_or_ne (v (xc P)⁻¹) 0 with h | h
  · rw [h] at l ⊢
    exact le_antisymm l zero_le
  · have h2 : v (xc P)⁻¹ ^ 2 < v (xc P)⁻¹ := by
      rw [sq]; exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h) hr
    have hv2 : v ((n : K) ^ 2 * (xc P)⁻¹) = v (xc P)⁻¹ := by
      rw [map_mul, map_pow, hn, one_pow, one_mul]
    rw [show (xc (n • P))⁻¹ = (n : K) ^ 2 * (xc P)⁻¹ + ((xc (n • P))⁻¹ - (n : K) ^ 2 * (xc P)⁻¹) by ring,
      Valuation.map_add_eq_of_lt_left v (d.trans_lt (h2.trans_eq hv2.symm)), hv2]

theorem fg : T.FormalGroupFirstOrder := by
  intro K _ Γ _ v W P Q hv hP hQ
  have hr : max (v (xc P)⁻¹) (v (xc Q)⁻¹) < 1 := max_lt (E1_u v hP).1 (E1_u v hQ).1
  obtain ⟨a, -, c, -⟩ := fgAdd v hv hP hQ hr (le_max_left _ _) (le_max_right _ _)
  refine ⟨a, ?_, c, fgStrict v hv hP hQ, fun m hm => ?_⟩
  · rcases hP with h | h
    · exact .inl (by rw [h, _root_.neg_zero])
    · exact .inr (by rw [xCoord_neg₄]; exact h)
  · obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [natCast_zsmul]
      exact valuation_inv_xc_nsmul v hv hP n (by simpa using hm)
    · rw [neg_smul, natCast_zsmul, xCoord_neg₄]
      exact valuation_inv_xc_nsmul v hv hP n (by simpa using hm)

end EllipticTateModule.WeierstrassFormalGroup
namespace EllipticTateModule
theorem loc : T.LocalParallelogramLaw := WeierstrassFormalGroup.loc
theorem fg : T.FormalGroupFirstOrder := WeierstrassFormalGroup.fg
end EllipticTateModule
