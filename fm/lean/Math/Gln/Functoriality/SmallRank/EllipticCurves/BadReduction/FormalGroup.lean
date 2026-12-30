import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {W : WeierstrassCurve K}

structure IntegralBInvariants (v : Valuation K Γ) (W : WeierstrassCurve K) : Prop where
  b₂ : v W.b₂ ≤ 1
  b₄ : v W.b₄ < 1
  b₆ : v W.b₆ < 1
  b₈ : v W.b₈ < 1
lemma IntegralBInvariants.le {v : Valuation K Γ} {W : WeierstrassCurve K} (h : IntegralBInvariants v W) : v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧ v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 :=
  ⟨h.b₂, h.b₄.le, h.b₆.le, h.b₈.le⟩

lemma valuation_formal_addition_estimates (hv : IntegralBInvariants v W) {u1 u2 : K} {r : Γ} (hr : r ≤ 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2 - 1) ≤ r ^ 2 ∧ v (WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2)) ≤ r ^ 2 := by
  obtain ⟨b2, b4, b6, b8⟩ := hv.le
  have hq : r ^ 2 ≤ 1 := pow_le_one' hr 2
  have hm : ∀ b x : K, v b ≤ 1 → v x ≤ r ^ 2 → v (b * x) ≤ r ^ 2 := fun b x hb hx => by
    rw [map_mul]; exact (mul_le_mul' hb hx).trans_eq (one_mul _)
  have hσ : v (u1 * u2) ≤ r ^ 2 := by rw [map_mul, sq]; exact mul_le_mul' h1 h2
  have hτ : v (u1 + u2) ≤ 1 := (v.map_add_le h1 h2).trans hr
  have hτσ := hm _ _ hτ hσ
  have hσ2 : v ((u1 * u2) ^ 2) ≤ r ^ 2 := by rw [sq]; exact hm _ _ (hσ.trans hq) hσ
  constructor
  · rw [show AdditionPolynomialA W u1 u2 - 1 = -(W.b₄ * (u1 * u2) + W.b₆ * ((u1 + u2) * (u1 * u2)) + W.b₈ * (u1 * u2) ^ 2) by
      simp only [AdditionPolynomialA]; ring, Valuation.map_neg]
    exact v.map_add_le (v.map_add_le (hm _ _ b4 hσ) (hm _ _ b6 hτσ)) (hm _ _ b8 hσ2)
  · rw [show WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2) = W.b₂ * (u1 * u2) + W.b₄ * ((u1 + u2) * (u1 * u2)) + W.b₆ * (u1 * u2) ^ 2 by
      simp only [WeierstrassAdditionMiddleCoeff]; ring]
    exact v.map_add_le (v.map_add_le (hm _ _ b2 hσ) (hm _ _ b4 hτσ)) (hm _ _ b6 hσ2)

lemma vAf (hv : IntegralBInvariants v W) {u1 u2 : K} {r : Γ} (hr : r < 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2) = 1 := by
  have h := (valuation_formal_addition_estimates v hv hr.le h1 h2).1
  have h' : v (AdditionPolynomialA W u1 u2 - 1) < v (1 : K) := by
    rw [map_one]; exact h.trans_lt (pow_lt_one₀ zero_le hr two_ne_zero)
  rw [show AdditionPolynomialA W u1 u2 = 1 + (AdditionPolynomialA W u1 u2 - 1) by ring, Valuation.map_add_eq_of_lt_left v h', map_one]

lemma inv_xCoord_add_sub_identities (hv : IntegralBInvariants v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    (P + Q).xRep 0 ≠ 0 ∧ (P - Q).xRep 0 ≠ 0 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ * (xc (P - Q))⁻¹) = ((xc P)⁻¹ - (xc Q)⁻¹) ^ 2 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ + (xc (P - Q))⁻¹) = WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ := by
  obtain ⟨c, e0, e1, e2⟩ := key W P Q (E1_u v hP).2 (E1_u v hQ).2
  have hA := vAf v hv hr h1 h2
  have hA0 : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hA; exact zero_ne_one hA
  rw [← e0] at hA0
  have hp : (P + Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  have hm : (P - Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [← e2, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp
  · rw [← e1, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp; ring

lemma fgAdd (hv : IntegralBInvariants v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    E1 v (P + Q) ∧ E1 v (P - Q) ∧ v (xc (P + Q))⁻¹ ≤ r ∧ v (xc (P - Q))⁻¹ ≤ r := by
  obtain ⟨hp, hm, hD, hB⟩ := inv_xCoord_add_sub_identities v hv hP hQ hr h1 h2
  have hA := vAf v hv hr h1 h2
  have hab := congrArg v hD
  have hs := congrArg v hB
  rw [map_mul, hA, one_mul] at hab hs
  have hDle : v (((xc P)⁻¹ - (xc Q)⁻¹) ^ 2) ≤ r ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (v.map_sub_le h1 h2) 2
  have hBle : v (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹) ≤ r := by
    rw [show WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ = 2 * ((xc P)⁻¹ + (xc Q)⁻¹) + (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ - 2 * ((xc P)⁻¹ + (xc Q)⁻¹)) by ring]
    refine v.map_add_le ?_ (((valuation_formal_addition_estimates v hv hr.le h1 h2).2).trans (by rw [sq]; exact mul_le_of_le_one_left' hr.le))
    rw [map_mul]; exact (mul_le_mul' (v2 v) (v.map_add_le h1 h2)).trans_eq (one_mul _)
  have l1 := ab1 v (r := r) (hs.trans_le hBle) (hab.trans_le hDle)
  have l2 := ab1 v (r := r) (a := (xc (P - Q))⁻¹) (b := (xc (P + Q))⁻¹) (by rw [add_comm]; exact hs.trans_le hBle)
    (by rw [mul_comm]; exact hab.trans_le hDle)
  exact ⟨E1_of v hp (l1.trans_lt hr), E1_of v hm (l2.trans_lt hr), l1, l2⟩

lemma fgStrict (hv : IntegralBInvariants v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q)
    (h : v (xc Q)⁻¹ < v (xc P)⁻¹) : v (xc (P + Q))⁻¹ = v (xc P)⁻¹ := by
  have hr := (E1_u v hP).1
  obtain ⟨-, -, hD, -⟩ := inv_xCoord_add_sub_identities v hv hP hQ hr le_rfl h.le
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

def GG (P : Pt W) (n : ℕ) : Prop := E1 v (n • P) ∧ v (xc (n • P))⁻¹ ≤ v (xc P)⁻¹ ∧
  v ((xc (n • P))⁻¹ - (n : K) ^ 2 * (xc P)⁻¹) ≤ v (xc P)⁻¹ ^ 2

lemma GG_add_two (hv : IntegralBInvariants v W) {P : Pt W} (hP : E1 v P) {n : ℕ} (h0 : GG v P n) (h1 : GG v P (n + 1)) :
    GG v P (n + 2) := by
  obtain ⟨-, -, d0⟩ := h0
  obtain ⟨e1, l1, d1⟩ := h1
  have hr := (E1_u v hP).1
  have hs : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n + 1)).symm
  have hd : (n + 1) • P - P = n • P := by rw [succ_nsmul, add_sub_cancel_right]
  obtain ⟨E, -, L, -⟩ := fgAdd v hv e1 hP hr l1 le_rfl
  obtain ⟨-, -, -, hB⟩ := inv_xCoord_add_sub_identities v hv e1 hP hr l1 le_rfl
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

lemma formalGroup_multiples_succ (hv : IntegralBInvariants v W) {P : Pt W} (hP : E1 v P) (n : ℕ) : GG v P n ∧ GG v P (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨.inl (zero_smul _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [xCoord_zero]
    · simp [xCoord_zero]
    · simpa using hP
    · simp
    · simp
  | succ n ih => exact ⟨ih.2, GG_add_two v hv hP ih.1 ih.2⟩

lemma valuation_inv_xCoord_nsmul (hv : IntegralBInvariants v W) {P : Pt W} (hP : E1 v P) (n : ℕ) (hn : v (n : K) = 1) :
    v (xc (n • P))⁻¹ = v (xc P)⁻¹ := by
  obtain ⟨-, l, d⟩ := (formalGroup_multiples_succ v hv hP n).1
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


def E0 (v : Valuation K Γ) {W : WeierstrassCurve K} (P : Pt W) : Prop := P.xRep 0 ≠ 0 ∧ v (xc P)⁻¹ ≤ 1

lemma valuation_formal_denominator_eq_one (hv : IntegralBInvariants v W) {u1 u2 : K} (h1 : v u1 ≤ 1) (h2 : v u2 ≤ 1) : v (AdditionPolynomialA W u1 u2) = 1 := by
  have hm : ∀ b x : K, v b < 1 → v x ≤ 1 → v (b * x) < 1 := fun b x hb hx => by
    rw [map_mul]; exact (mul_le_of_le_one_right' hx).trans_lt hb
  have hσ : v (u1 * u2) ≤ 1 := by rw [map_mul]; exact mul_le_one' h1 h2
  have hτ : v (u1 + u2) ≤ 1 := v.map_add_le h1 h2
  have h' : v (AdditionPolynomialA W u1 u2 - 1) < v (1 : K) := by
    rw [map_one, show AdditionPolynomialA W u1 u2 - 1 = -(W.b₄ * (u1 * u2) + W.b₆ * ((u1 + u2) * (u1 * u2)) + W.b₈ * (u1 * u2) ^ 2) by
      simp only [AdditionPolynomialA]; ring, Valuation.map_neg]
    refine v.map_add_lt (v.map_add_lt (hm _ _ hv.b₄ hσ) (hm _ _ hv.b₆ ?_)) (hm _ _ hv.b₈ ?_)
    · rw [map_mul]; exact mul_le_one' hτ hσ
    · rw [map_pow]; exact pow_le_one' hσ 2
  rw [show AdditionPolynomialA W u1 u2 = 1 + (AdditionPolynomialA W u1 u2 - 1) by ring, Valuation.map_add_eq_of_lt_left v h', map_one]

theorem nonsingularReduction_add_sub (hv : IntegralBInvariants v W) {P Q : Pt W} (hP : E0 v P) (hQ : E0 v Q) : E0 v (P + Q) ∧ E0 v (P - Q) := by
  obtain ⟨c, e0, e1, e2⟩ := key W P Q hP.1 hQ.1
  have hA := valuation_formal_denominator_eq_one v hv hP.2 hQ.2
  have hA0 : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hA; exact zero_ne_one hA
  have hA1 := hA0
  rw [← e0] at hA1
  have hp : (P + Q).xRep 0 ≠ 0 := fun h => hA1 (by rw [h]; ring)
  have hm : (P - Q).xRep 0 ≠ 0 := fun h => hA1 (by rw [h]; ring)
  have hD : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ * (xc (P - Q))⁻¹) = ((xc P)⁻¹ - (xc Q)⁻¹) ^ 2 := by
    rw [← e2, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp
  have hB : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ + (xc (P - Q))⁻¹) = WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ := by
    rw [← e1, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp; ring
  have hab := congrArg v hD
  have hs := congrArg v hB
  rw [map_mul, hA, one_mul] at hab hs
  have hDle : v (((xc P)⁻¹ - (xc Q)⁻¹) ^ 2) ≤ 1 ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (v.map_sub_le hP.2 hQ.2) 2
  have hBle : v (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹) ≤ 1 := by
    obtain ⟨b2, b4, b6, -⟩ := hv.le
    have hσ : v ((xc P)⁻¹ * (xc Q)⁻¹) ≤ 1 := by rw [map_mul]; exact mul_le_one' hP.2 hQ.2
    have hτ : v ((xc P)⁻¹ + (xc Q)⁻¹) ≤ 1 := v.map_add_le hP.2 hQ.2
    have hm2 : ∀ a b : K, v a ≤ 1 → v b ≤ 1 → v (a * b) ≤ 1 := fun a b ha hb => by
      rw [map_mul]; exact mul_le_one' ha hb
    simp only [WeierstrassAdditionMiddleCoeff]
    refine v.map_add_le (v.map_add_le (v.map_add_le (hm2 _ _ (v2 v) hτ) (hm2 _ _ b2 hσ)) (hm2 _ _ b4 (hm2 _ _ hτ hσ))) (hm2 _ _ b6 ?_)
    rw [map_pow]; exact pow_le_one' hσ 2
  have l1 := ab1 v (r := 1) (hs.trans_le hBle) (hab.trans_le hDle)
  have l2 := ab1 v (r := 1) (a := (xc (P - Q))⁻¹) (b := (xc (P + Q))⁻¹) (by rw [add_comm]; exact hs.trans_le hBle)
    (by rw [mul_comm]; exact hab.trans_le hDle)
  exact ⟨⟨hp, l1⟩, hm, l2⟩

lemma nonsingularReduction_of_kernel {P : Pt W} (h : E1 v P) : E0 v P := ⟨(E1_u v h).2, (E1_u v h).1.le⟩
lemma nonsingularReduction_zero : E0 v (0 : Pt W) := ⟨by simp [Affine.Point.xRep_zero], by simp [xCoord_zero]⟩

theorem tor_E1 (hv : IntegralBInvariants v W) {P : Pt W} (hP : E1 v P) {n : ℕ} (hn : v (n : K) = 1) (h0 : n • P = 0) : P = 0 := by
  have := valuation_inv_xCoord_nsmul v hv hP n hn
  rw [h0, xCoord_zero, inv_zero, _root_.map_zero, eq_comm, map_eq_zero, inv_eq_zero] at this
  refine hP.resolve_right fun c => ?_
  simp [this] at c
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

lemma le_sq {a : Γ} (h : 1 ≤ a) : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left' h
lemma one_le_of_pow {a : Γ} {n : ℕ} (hn : n ≠ 0) (h : 1 ≤ a ^ n) : 1 ≤ a := by
  by_contra c; exact absurd h (not_le.2 (pow_lt_one₀ zero_le (not_le.1 c) hn))
lemma v_nat (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (map_one v).le
lemma valuation_ofNat_le_one (n : ℕ) [n.AtLeastTwo] : v (OfNat.ofNat n : K) ≤ 1 := by
  rw [← Nat.cast_ofNat (R := K)]; exact v_nat v _
lemma mul_lt_self {a b : Γ} (ha : a < 1) (hb : b ≠ 0) : a * b < b :=
  mul_lt_of_lt_one_left (zero_lt_iff.mpr hb) ha

variable {v} {A B : K}
lemma e0_val (hA : v A < 1) (hB : v B < 1) {x y : K} (he : y * (y + x) = x ^ 3 + A * x + B) (hx : 1 ≤ v x) :
    v y = v (y + x) ∧ v y ^ 2 = v x ^ 3 := by
  have x0 : v x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have h3 : 1 ≤ v x ^ 3 := one_le_pow₀ hx
  have hAx : v (A * x + B) < v (x ^ 3) := by
    rw [map_pow]
    refine v.map_add_lt ?_ (hB.trans_le h3)
    rw [map_mul]
    refine (mul_lt_self hA x0).trans_le ?_
    exact le_self_pow₀ hx (by norm_num)
  have hf : v (y * (y + x)) = v x ^ 3 := by
    rw [he, add_assoc, Valuation.map_add_eq_of_lt_left v (by simpa [add_assoc] using hAx), map_pow]
  rw [map_mul] at hf
  have aux : ∀ {a b : Γ}, a < b → 1 ≤ b → a * b = b ^ 3 → False := fun {a b} h hb e => by
    have b0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
    have : a = b ^ 2 := mul_right_cancel₀ b0 (by rw [e, pow_succ b 2])
    exact absurd (le_sq hb) (not_le.2 (this ▸ h))
  have key : v y = v (y + x) := by
    rcases lt_trichotomy (v y) (v (y + x)) with h | h | h
    · have e : v x = v (y + x) := by
        have := Valuation.map_sub_eq_of_lt_left v h
        rwa [add_sub_cancel_left] at this
      exact (aux h (e ▸ hx) (by rw [hf, e])).elim
    · exact h
    · have e : v x = v y := by
        have := Valuation.map_sub_eq_of_lt_right v h
        rwa [add_sub_cancel_left] at this
      exact (aux h (e ▸ hx) (by rw [mul_comm, hf, e])).elim
  exact ⟨key, by rw [sq]; nth_rw 2 [key]; exact hf⟩

theorem three_core (hA : v A < 1) (hB : v B < 1) {x₁ x₂ x₃ s n : K}
    (h1 : x₁ + x₂ + x₃ = s ^ 2 + s) (h2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * s * n - n)
    (h3 : x₁ * x₂ * x₃ = n ^ 2 - B) (v₁ : 1 ≤ v x₁) (v₂ : 1 ≤ v x₂) (v₃ : 1 ≤ v x₃)
    (e₁ : (s * x₁ + n) * (s * x₁ + n + x₁) = x₁ ^ 3 + A * x₁ + B)
    (e₂ : (s * x₂ + n) * (s * x₂ + n + x₂) = x₂ ^ 3 + A * x₂ + B)
    (e₃ : (s * x₃ + n) * (s * x₃ + n + x₃) = x₃ ^ 3 + A * x₃ + B) :
    v ((s * x₁ + n + x₁) * (s * x₂ + n + x₂) * (s * x₃ + n + x₃) -
      (s * x₁ + n) * (s * x₂ + n) * (s * x₃ + n)) < v ((s * x₁ + n) * (s * x₂ + n) * (s * x₃ + n)) := by
  obtain ⟨-, y₁⟩ := e0_val hA hB e₁ v₁
  obtain ⟨-, y₂⟩ := e0_val hA hB e₂ v₂
  obtain ⟨-, y₃⟩ := e0_val hA hB e₃ v₃
  have Ia : (s * x₁ + n) * (s * x₂ + n) * (s * x₃ + n) = n ^ 3 + s ^ 2 * n * A - s ^ 3 * B := by
    linear_combination s ^ 3 * h3 + s ^ 2 * n * h2 + s * n ^ 2 * h1
  have Ib : (s * x₁ + n + x₁) * (s * x₂ + n + x₂) * (s * x₃ + n + x₃) - (s * x₁ + n) * (s * x₂ + n) * (s * x₃ + n) =
      (2 * s + 1) * n * A - (3 * s ^ 2 + 3 * s + 1) * B := by
    linear_combination (3 * s ^ 2 + 3 * s + 1) * h3 + (2 * s + 1) * n * h2 + n ^ 2 * h1
  have o₁ := one_le_of_pow two_ne_zero (y₁ ▸ one_le_pow₀ v₁ : 1 ≤ v (s * x₁ + n) ^ 2)
  have o₂ := one_le_of_pow two_ne_zero (y₂ ▸ one_le_pow₀ v₂ : 1 ≤ v (s * x₂ + n) ^ 2)
  have o₃ := one_le_of_pow two_ne_zero (y₃ ▸ one_le_pow₀ v₃ : 1 ≤ v (s * x₃ + n) ^ 2)
  have P1 : 1 ≤ v (n ^ 3 + s ^ 2 * n * A - s ^ 3 * B) := by
    rw [← Ia, map_mul, map_mul]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le o₁ o₂) o₃
  set S : Γ := max 1 (v s) with hS
  have S1 : 1 ≤ S := le_max_left _ _
  have Ss : v s ≤ S := le_max_right _ _
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have hA0 : ∀ c : Γ, c ≠ 0 → v A * c < c := fun c hc => mul_lt_self hA hc
  have hB0 : ∀ c : Γ, c ≠ 0 → v B * c < c := fun c hc => mul_lt_self hB hc
  have hn : S ≤ v n := by
    by_contra hc
    rw [not_le] at hc
    rcases le_or_gt (v s) 1 with h | h
    · have S_1 : S = 1 := max_eq_left h
      rw [S_1] at hc
      refine absurd P1 (not_le.2 ?_)
      refine Valuation.map_sub_lt v (v.map_add_lt ?_ ?_) ?_
      · rw [map_pow]; exact pow_lt_one₀ zero_le hc (by norm_num)
      · rw [map_mul, map_mul, map_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' (pow_le_one' h 2) hc.le) zero_le hA
      · rw [map_mul, map_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one' h 3) zero_le hB
    · have S_s : S = v s := max_eq_right h.le
      rw [S_s] at hc
      have s0 : v s ≠ 0 := (zero_lt_one.trans h).ne'
      have hsum : v (s ^ 2 + s) = v s ^ 2 := by
        rw [Valuation.map_add_eq_of_lt_left v (by rw [map_pow]; exact lt_of_le_of_lt (le_refl _) (lt_self_pow₀ h (by norm_num))), map_pow]
      have norms_le_uniformBound : ∃ y : Γ, 1 ≤ y ∧ v s ^ 3 ≤ y ∧ y ≤ v (n ^ 3 + s ^ 2 * n * A - s ^ 3 * B) := by
        have hm : v s ^ 2 ≤ max (max (v x₁) (v x₂)) (v x₃) := by
          rw [← hsum, ← h1]; exact Valuation.map_add _ _ _ |>.trans (max_le_max (Valuation.map_add _ _ _) le_rfl)
        have up : ∀ {a b : Γ}, v s ^ 2 ≤ a → b ^ 2 = a ^ 3 → v s ^ 3 ≤ b := fun {a b} h1 h2 => by
          by_contra c
          rw [not_le] at c
          have : b ^ 2 < (v s ^ 3) ^ 2 := pow_lt_pow_left₀ c zero_le two_ne_zero
          rw [h2, show (v s ^ 3) ^ 2 = (v s ^ 2) ^ 3 by rw [← pow_mul, ← pow_mul]] at this
          exact absurd (pow_le_pow_left' h1 3) (not_le.2 this)
        rw [← Ia, map_mul, map_mul]
        rcases le_max_iff.1 hm with h' | h'
        · rcases le_max_iff.1 h' with h' | h'
          · exact ⟨_, o₁, up h' y₁, (le_mul_of_one_le_right' o₂).trans (le_mul_of_one_le_right' o₃)⟩
          · exact ⟨_, o₂, up h' y₂, (le_mul_of_one_le_left' o₁).trans (le_mul_of_one_le_right' o₃)⟩
        · exact ⟨_, o₃, up h' y₃, le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le o₁ o₂)⟩
      obtain ⟨y, -, b1, b2⟩ := norms_le_uniformBound
      refine absurd (b1.trans b2) (not_le.2 ?_)
      refine Valuation.map_sub_lt v (v.map_add_lt ?_ ?_) ?_
      · rw [map_pow]; exact pow_lt_pow_left₀ hc zero_le (by norm_num)
      · rw [map_mul, map_mul, map_pow]
        calc v s ^ 2 * v n * v A ≤ v s ^ 2 * v s * v A := by gcongr
          _ = v A * v s ^ 3 := by rw [← pow_succ, mul_comm]
          _ < v s ^ 3 := hA0 _ (pow_ne_zero _ s0)
      · rw [map_mul, map_pow, mul_comm]; exact hB0 _ (pow_ne_zero _ s0)
  have N1 : 1 ≤ v n := S1.trans hn
  have N0 : v n ≠ 0 := (zero_lt_one.trans_le N1).ne'
  have N3 : v n ^ 3 ≠ 0 := pow_ne_zero _ N0
  have sn : v s ≤ v n := Ss.trans hn
  have t1 : v (s ^ 2 * n * A) < v n ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc v s ^ 2 * v n * v A ≤ v n ^ 2 * v n * v A := by gcongr
      _ = v A * v n ^ 3 := by rw [← pow_succ, mul_comm]
      _ < v n ^ 3 := hA0 _ N3
  have t2 : v (s ^ 3 * B) < v n ^ 3 := by
    rw [map_mul, map_pow, mul_comm]
    exact (mul_le_mul' le_rfl (pow_le_pow_left' sn 3)).trans_lt (hB0 _ N3)
  have va : v (n ^ 3 + s ^ 2 * n * A - s ^ 3 * B) = v n ^ 3 := by
    rw [add_sub_assoc, Valuation.map_add_eq_of_lt_left v (by rw [map_pow]; exact Valuation.map_sub_lt v t1 t2), map_pow]
  rw [Ib, Ia, va]
  have lin : v (2 * s + 1) ≤ v n := by
    refine v.map_add_le ?_ ((map_one v).le.trans N1)
    rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_ofNat_le_one v 2)).trans sn
  have qd : v (3 * s ^ 2 + 3 * s + 1) ≤ v n ^ 2 := by
    have n2 := le_sq N1
    refine v.map_add_le (v.map_add_le ?_ ?_) ((map_one v).le.trans (one_le_pow₀ N1))
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_left' (valuation_ofNat_le_one v 3)).trans (pow_le_pow_left' sn 2)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_ofNat_le_one v 3)).trans (sn.trans n2)
  refine Valuation.map_sub_lt v ?_ ?_
  · rw [map_mul, map_mul]
    calc v (2 * s + 1) * v n * v A ≤ v n ^ 2 * v A := by rw [sq]; gcongr
      _ ≤ v n ^ 3 * v A := mul_le_mul' (pow_le_pow_right₀ N1 (by norm_num)) le_rfl
      _ = v A * v n ^ 3 := mul_comm _ _
      _ < v n ^ 3 := hA0 _ N3
  · rw [map_mul, mul_comm]
    calc v B * v (3 * s ^ 2 + 3 * s + 1) ≤ v B * v n ^ 3 :=
          mul_le_mul' le_rfl (qd.trans (pow_le_pow_right₀ N1 (by norm_num)))
      _ < v n ^ 3 := hB0 _ N3

def Cv (A B : K) : WeierstrassCurve K := ⟨1, 0, 0, A, B⟩
def cc {W : WeierstrassCurve K} : Pt W → K
  | .zero => 1
  | .some x y _ => (y + x) / y
lemma cc_zero {W : WeierstrassCurve K} : cc (0 : Pt W) = 1 := rfl
lemma eqn {x y : K} (h : (Cv A B).toAffine.Equation x y) : y * (y + x) = x ^ 3 + A * x + B := by
  have := (Affine.equation_iff ..).1 h
  simp only [Cv] at this
  linear_combination this
lemma ib (hA : v A < 1) (hB : v B < 1) : IntegralBInvariants v (Cv A B) := by
  have h2 : ∀ c d : K, v c ≤ 1 → v d < 1 → v (c * d) < 1 := fun c d hc hd => by
    rw [map_mul]; exact (mul_le_of_le_one_left' hc).trans_lt hd
  refine ⟨by simp [WeierstrassCurve.b₂, Cv], ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.b₄, Cv]
    simpa using h2 2 A (valuation_ofNat_le_one v 2) hA
  · simp only [WeierstrassCurve.b₆, Cv]
    simpa using h2 4 B (valuation_ofNat_le_one v 4) hB
  · simp only [WeierstrassCurve.b₈, Cv]
    have : v (B - A ^ 2) < 1 := Valuation.map_sub_lt v hB (by rw [map_pow]; exact pow_lt_one₀ zero_le hA two_ne_zero)
    convert this using 2
    ring
variable {W : WeierstrassCurve K}
lemma nonsingularReduction_some_iff {x y : K} {h : W.toAffine.Nonsingular x y} : E0 v (.some x y h : Pt W) ↔ x ≠ 0 ∧ 1 ≤ v x := by
  have e : (Point.some x y h : Pt W).xRep 0 = x := by simp [Point.xRep_some]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨by rwa [e], ?_⟩⟩
  · rw [e] at a
    refine ⟨a, ?_⟩
    have : v x⁻¹ ≤ 1 := b
    rw [map_inv₀] at this
    exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero v).2 a))).1 this
  · show v x⁻¹ ≤ 1
    rw [map_inv₀]
    exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero v).2 a))).2 b
lemma e0_ne (hA : v A < 1) (hB : v B < 1) {x y : K} (he : y * (y + x) = x ^ 3 + A * x + B) (hx : 1 ≤ v x) :
    y ≠ 0 ∧ y + x ≠ 0 := by
  obtain ⟨e1, e2⟩ := e0_val hA hB he hx
  have x3 : v x ^ 3 ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hx).ne'
  have y0 : y ≠ 0 := fun h => x3 (by rw [← e2, h]; simp)
  exact ⟨y0, fun h => y0 ((map_eq_zero v).1 (by rw [e1, h, _root_.map_zero]))⟩
theorem cc_add (hA : v A < 1) (hB : v B < 1) {P Q : Pt (Cv A B)} (hP : E0 v P) (hQ : E0 v Q) :
    v (cc (P + Q) - cc P * cc Q) < 1 := by
  rcases exPt _ P with rfl | ⟨x₁, y₁, h₁, rfl⟩
  · simp [cc_zero]
  rcases exPt _ Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
  · simp [cc_zero]
  obtain ⟨z₁, v₁⟩ := nonsingularReduction_some_iff.1 hP
  obtain ⟨z₂, v₂⟩ := nonsingularReduction_some_iff.1 hQ
  have e₁ := eqn h₁.1
  have e₂ := eqn h₂.1
  obtain ⟨a₁, b₁⟩ := e0_ne hA hB e₁ v₁
  obtain ⟨a₂, b₂⟩ := e0_ne hA hB e₂ v₂
  by_cases c : x₁ = x₂ ∧ y₁ = (Cv A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq c.1 c.2]
    obtain ⟨rfl, hy⟩ := c
    simp only [Affine.negY, Cv, one_mul, sub_zero] at hy
    subst hy
    have : cc (Point.some x₁ (-y₂ - x₁) h₁) * cc (Point.some x₁ y₂ h₂) = 1 := by
      have n1 : -y₂ - x₁ + x₁ ≠ 0 := by simpa using a₂
      simp only [cc]
      field_simp
      ring
    simp [this, cc_zero]
  have hR := (nonsingularReduction_add_sub v (ib hA hB) hP hQ).1
  rw [Point.add_some c] at hR ⊢
  have h₃ := nonsingular_add h₁ h₂ c
  rw [nonsingularReduction_some_iff] at hR
  have hpoly := Affine.addPolynomial_slope h₁.1 h₂.1 c
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hpoly
  have hp2 := congrArg Cubic.b hpoly
  have hp3 := congrArg Cubic.c hpoly
  have hp4 := congrArg Cubic.d hpoly
  have e₃ := eqn h₃.1
  have hL2 : y₂ = (Cv A B).toAffine.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - (Cv A B).toAffine.slope x₁ x₂ y₁ y₂ * x₁) := by
    by_cases hx : x₁ = x₂
    · subst hx
      rw [Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl fun h => c ⟨rfl, h⟩]; ring
    · rw [Affine.slope_of_X_ne hx]
      have : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  simp only [cc]
  clear h₃ hP hQ c hpoly
  generalize (Cv A B).toAffine.slope x₁ x₂ y₁ y₂ = s at *
  have r1 : (Cv A B).toAffine.a₁ = 1 := rfl
  have r2 : (Cv A B).toAffine.a₂ = 0 := rfl
  have r3 : (Cv A B).toAffine.a₃ = 0 := rfl
  have r4 : (Cv A B).toAffine.a₄ = A := rfl
  have r6 : (Cv A B).toAffine.a₆ = B := rfl
  have hy₃ : (Cv A B).toAffine.addY x₁ x₂ y₁ s = -(s * ((Cv A B).toAffine.addX x₁ x₂ s - x₁) + y₁) - (Cv A B).toAffine.addX x₁ x₂ s := by
    simp only [Affine.addY, Affine.negY, Affine.negAddY, r1, r3]; ring
  have hx₃ : (Cv A B).toAffine.addX x₁ x₂ s = s ^ 2 + s - x₁ - x₂ := by
    simp only [Affine.addX, r1, r2]; ring
  rw [hy₃] at e₃ ⊢
  dsimp only at hp2 hp3 hp4
  simp only [r1, r2, r3, r4, r6] at hp2 hp3 hp4
  generalize (Cv A B).toAffine.addX x₁ x₂ s = x₃ at *
  have L1 : s * x₁ + (y₁ - s * x₁) = y₁ := by ring
  have L3 : s * x₃ + (y₁ - s * x₁) = s * (x₃ - x₁) + y₁ := by ring
  generalize hl : s * (x₃ - x₁) + y₁ = l at *
  have E3 : l * (l + x₃) = x₃ ^ 3 + A * x₃ + B := by linear_combination e₃
  have key := three_core hA hB (n := y₁ - s * x₁) (s := s) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (by rw [hx₃]; ring)
    (by linear_combination -hp3) (by linear_combination hp4) v₁ v₂ hR.2 (by rwa [L1]) (by rwa [← hL2]) (by rwa [L3])
  rw [L1, ← hL2, L3] at key
  obtain ⟨c₀, -⟩ := e0_val hA hB E3 hR.2
  obtain ⟨l0, m0⟩ := e0_ne hA hB E3 hR.2
  have q0 : -l - x₃ ≠ 0 := fun h => m0 (by linear_combination -h)
  have e : (-l - x₃ + x₃) / (-l - x₃) - (y₁ + x₁) / y₁ * ((y₂ + x₂) / y₂) =
      -((y₁ + x₁) * (y₂ + x₂) * (l + x₃) - y₁ * y₂ * l) / (y₁ * y₂ * (l + x₃)) := by
    have q1 : l + x₃ ≠ 0 := m0
    rw [show -l - x₃ = -(l + x₃) by ring, show -(l + x₃) + x₃ = -l by ring, neg_div_neg_eq]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_neg]
  have d0 : v (y₁ * y₂ * (l + x₃)) ≠ 0 := (map_ne_zero v).2 (mul_ne_zero (mul_ne_zero a₁ a₂) m0)
  rw [div_lt_one₀ (zero_lt_iff.2 d0), map_mul _ _ (l + x₃), ← c₀, ← map_mul]
  exact key
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {A B : K}

theorem cc_one (hA : v A < 1) (hB : v B < 1) {P : Pt (Cv A B)} (hP : E0 v P) : v (cc P) = 1 := by
  rcases exPt _ P with rfl | ⟨x, y, h, rfl⟩
  · simp [cc_zero]
  obtain ⟨z, vx⟩ := nonsingularReduction_some_iff.1 hP
  obtain ⟨e, -⟩ := e0_val hA hB (eqn h.1) vx
  obtain ⟨y0, -⟩ := e0_ne hA hB (eqn h.1) vx
  simp only [cc]
  rw [map_div₀, ← e, div_self ((map_ne_zero v).2 y0)]

theorem cc_ker (hA : v A < 1) (hB : v B < 1) {P : Pt (Cv A B)} (hP : E0 v P) : v (cc P - 1) < 1 ↔ E1 v P := by
  rcases exPt _ P with rfl | ⟨x, y, h, rfl⟩
  · exact ⟨fun _ => .inl rfl, fun _ => by simp [cc_zero]⟩
  obtain ⟨z, vx⟩ := nonsingularReduction_some_iff.1 hP
  obtain ⟨-, e⟩ := e0_val hA hB (eqn h.1) vx
  obtain ⟨y0, -⟩ := e0_ne hA hB (eqn h.1) vx
  have : cc (Point.some x y h) - 1 = x / y := by simp only [cc]; field_simp; ring
  rw [this, map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero v).2 y0))]
  have E : E1 v (Point.some x y h : Pt (Cv A B)) ↔ 1 < v x :=
    ⟨fun c => c.resolve_left (by simp) , .inr⟩
  rw [E]
  have x0 : v x ≠ 0 := (map_ne_zero v).2 z
  constructor
  · intro c
    refine lt_of_le_of_ne vx fun q => ?_
    rw [← q, one_pow] at e
    have : v y = 1 := by
      by_contra n
      rcases lt_or_gt_of_ne n with l | l
      · exact absurd e (pow_lt_one₀ zero_le l two_ne_zero).ne
      · exact absurd e (one_lt_pow₀ l two_ne_zero).ne'
    rw [← q, this] at c
    exact lt_irrefl _ c
  · intro c
    by_contra n
    rw [not_lt] at n
    have h2 : v y ^ 2 ≤ v x ^ 2 := pow_le_pow_left' n 2
    rw [e] at h2
    exact absurd (pow_lt_pow_right₀ c (show 2 < 3 by norm_num)) (not_lt.2 h2)

lemma node_val (hA : v A < 1) (hB : v B < 1) {x y : K} (he : y * (y + x) = x ^ 3 + A * x + B) (hx : v x < 1) :
    v y < 1 ∧ v (y + x) < 1 := by
  have hf : v (y * (y + x)) < 1 := by
    rw [he]
    refine v.map_add_lt (v.map_add_lt ?_ ?_) hB
    · rw [map_pow]; exact pow_lt_one₀ zero_le hx (by norm_num)
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hA.le zero_le hx
  rw [map_mul] at hf
  have aux : ∀ {a b : K}, v (a - b) < 1 → 1 ≤ v a → v a = v b := fun {a b} h h1 =>
    (Valuation.map_eq_of_sub_lt v (by rw [Valuation.map_sub_swap]; exact h.trans_le h1)).symm
  by_cases h1 : 1 ≤ v y
  · have : v y = v (y + x) := (aux (a := y) (b := y + x) (by simpa using hx) h1)
    rw [← this] at hf
    exact absurd hf (not_lt.2 (one_le_mul_of_one_le_of_one_le h1 h1))
  by_cases h2 : 1 ≤ v (y + x)
  · have : v (y + x) = v y := (aux (a := y + x) (b := y) (by simpa using hx) h2)
    rw [this] at hf
    exact absurd hf (not_lt.2 (one_le_mul_of_one_le_of_one_le (this ▸ h2) (this ▸ h2)))
  exact ⟨not_le.1 h1, not_le.1 h2⟩

lemma node_bd (hAB : v A ≤ v B) (hB0 : B ≠ 0) {x y : K} (he : y * (y + x) = x ^ 3 + A * x + B)
    {m : Γ} (hm : m < 1) (h1 : v y ≤ m) (h2 : v (y + x) ≤ m) : v B ≤ m ^ 2 := by
  by_contra c
  rw [not_le] at c
  have b0 : v B ≠ 0 := (map_ne_zero v).2 hB0
  have vx : v x ≤ m := by
    have : x = (y + x) - y := by ring
    rw [this]; exact v.map_sub_le h2 h1
  have m2 : m ^ 3 ≤ m ^ 2 := pow_le_pow_of_le_one zero_le hm.le (by norm_num)
  have t1 : v (x ^ 3) < v B := by
    rw [map_pow]; exact (pow_le_pow_left' vx 3).trans_lt (m2.trans_lt c)
  have t2 : v (A * x) < v B := by
    rw [map_mul]
    exact (mul_le_mul' hAB le_rfl).trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 b0) (vx.trans_lt hm))
  have : v (y * (y + x)) = v B := by
    rw [he, add_comm, Valuation.map_add_eq_of_lt_left v (v.map_add_lt t1 t2)]
  rw [map_mul] at this
  have le : v y * v (y + x) ≤ m ^ 2 := by rw [sq]; exact mul_le_mul' h1 h2
  exact absurd (this ▸ le) (not_le.2 c)

def Cl (v : Valuation K Γ) (a b a' b' : K) : Prop := (v a < v b ∧ v a' < v b' ∧ v b = v b') ∨
  (v b < v a ∧ v b' < v a' ∧ v a = v a') ∨ (v a = v b ∧ v a' = v b' ∧ v a = v a')

lemma nn (hAB : v A ≤ v B) (hB0 : B ≠ 0) {x₁ x₂ a₁ b₁ a₂ b₂ : K} (ha : b₁ = a₁ + x₁) (hb : b₂ = a₂ + x₂)
    (e₁ : a₁ * b₁ = x₁ ^ 3 + A * x₁ + B) (e₂ : a₂ * b₂ = x₂ ^ 3 + A * x₂ + B) (l₁ : v a₁ < 1) (l₂ : v b₁ < 1)
    (h : Cl v a₁ b₁ a₂ b₂) : v (a₁ + b₂) = v (b₁ + a₂) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [Valuation.map_add_eq_of_lt_right v (h3 ▸ h1), Valuation.map_add_eq_of_lt_left v (h3 ▸ h2), h3]
  · rw [Valuation.map_add_eq_of_lt_left v (h2.trans_eq h3.symm), Valuation.map_add_eq_of_lt_right v (h1.trans_eq h3), h3]
  · obtain ⟨w, hw⟩ : ∃ w, w = v a₁ := ⟨_, rfl⟩
    rw [← hw] at h1 h3 l₁
    have b1 : v b₁ = w := h1.symm
    have a2 : v a₂ = w := h3.symm
    have b2 : v b₂ = w := h2.symm.trans h3.symm
    have wB : v B ≤ w ^ 2 := by
      subst ha
      exact node_bd hAB hB0 e₁ l₁ hw.ge b1.le
    have w0 : w ≠ 0 := fun c => (map_ne_zero v).2 hB0 (by simpa [c] using wB)
    have vx₁ : v x₁ ≤ w := by
      rw [show x₁ = b₁ - a₁ by rw [ha]; ring]; exact v.map_sub_le b1.le hw.ge
    have vx₂ : v x₂ ≤ w := by
      rw [show x₂ = b₂ - a₂ by rw [hb]; ring]; exact v.map_sub_le b2.le a2.le
    have vg : v (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + A) < w := by
      have w2 : w ^ 2 < w := by rw [sq]; exact mul_lt_self l₁ w0
      refine v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) (hAB.trans_lt (wB.trans_lt w2))
      · rw [map_pow]; exact (pow_le_pow_left' vx₁ 2).trans_lt w2
      · rw [map_mul]; exact (mul_le_mul' vx₁ vx₂).trans_lt (by rwa [← sq])
      · rw [map_pow]; exact (pow_le_pow_left' vx₂ 2).trans_lt w2
    generalize hg : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + A = g at vg
    have E : (b₁ + a₂) * (-b₂ + (a₁ + b₂ + -g)) = (a₁ + b₂) * (a₂ + -g) := by
      rw [← hg]; subst ha hb; linear_combination e₁ - e₂
    have E' : (a₁ + b₂) * (-a₂ + (b₁ + a₂ + g)) = (b₁ + a₂) * (b₂ + g) := by linear_combination E
    have le₁ : v (a₁ + b₂) ≤ w := v.map_add_le hw.ge b2.le
    have le₂ : v (b₁ + a₂) ≤ w := v.map_add_le b1.le a2.le
    generalize a₁ + b₂ = n₁ at *
    generalize b₁ + a₂ = n₂ at *
    have dom : ∀ u z : K, v u = w → v z < w → v (u + z) = w := fun u z h1 h2 => by
      rw [Valuation.map_add_eq_of_lt_left v (h1 ▸ h2), h1]
    have mg : v (-g) < w := by rwa [Valuation.map_neg]
    have nb : v (-b₂) = w := by rwa [Valuation.map_neg]
    have na : v (-a₂) = w := by rwa [Valuation.map_neg]
    by_cases c1 : v n₁ < w
    · have := congrArg v E
      rw [map_mul, map_mul, dom _ _ nb (v.map_add_lt c1 mg), dom _ _ a2 mg] at this
      exact (mul_right_cancel₀ w0 this).symm
    by_cases c2 : v n₂ < w
    · have := congrArg v E'
      rw [map_mul, map_mul, dom _ _ na (v.map_add_lt c2 vg), dom _ _ b2 vg] at this
      exact mul_right_cancel₀ w0 this
    exact (le_antisymm le₁ (not_lt.1 c1)).trans (le_antisymm le₂ (not_lt.1 c2)).symm

lemma tw (hAB : v A ≤ v B) (hB0 : B ≠ 0) {x y : K} (he : y * (y + x) = x ^ 3 + A * x + B) (l : v y < 1)
    (h : v y = v (y + x)) : v (3 * x ^ 2 + A) < v y := by
  have wB : v B ≤ v y ^ 2 := node_bd hAB hB0 he l le_rfl h.ge
  have w0 : v y ≠ 0 := fun c => (map_ne_zero v).2 hB0 (by simpa [c] using wB)
  have w2 : v y ^ 2 < v y := by rw [sq]; exact mul_lt_self l w0
  have vx : v x ≤ v y := by
    rw [show x = (y + x) - y by ring]; exact v.map_sub_le h.ge le_rfl
  refine v.map_add_lt ?_ (hAB.trans_lt (wB.trans_lt w2))
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_left' (valuation_ofNat_le_one v 3)).trans_lt ((pow_le_pow_left' vx 2).trans_lt w2)

lemma nonsingularReduction_of_slope {W : WeierstrassCurve K} (hW1 : W.a₁ = 1) (hW2 : W.a₂ = 0) {x₁ x₂ s y : K}
    (l₁ : v x₁ < 1) (l₂ : v x₂ < 1) (hs : v s = v (s + 1)) {h : W.toAffine.Nonsingular (W.toAffine.addX x₁ x₂ s) y} :
    E0 v (.some _ _ h : Pt W) := by
  have s1 : 1 ≤ v s := by
    by_contra c
    rw [not_le] at c
    rw [add_comm, Valuation.map_add_eq_of_lt_left v (by simpa using c), map_one] at hs
    exact absurd hs c.ne
  have hx : W.toAffine.addX x₁ x₂ s = s * (s + 1) + -(x₁ + x₂) := by
    simp only [Affine.addX, hW1, hW2]; ring
  have vm : v (s * (s + 1)) = v s ^ 2 := by rw [map_mul, ← hs, sq]
  have lt : v (-(x₁ + x₂)) < v (s * (s + 1)) := by
    rw [Valuation.map_neg, vm]; exact (v.map_add_lt l₁ l₂).trans_le (one_le_pow₀ s1)
  have vv : v (W.toAffine.addX x₁ x₂ s) = v s ^ 2 := by
    rw [hx, Valuation.map_add_eq_of_lt_left v lt, vm]
  refine nonsingularReduction_some_iff.2 ⟨fun e => ?_, vv ▸ one_le_pow₀ s1⟩
  rw [e, _root_.map_zero] at vv
  exact absurd vv (pow_ne_zero _ (zero_lt_one.trans_le s1).ne').symm

theorem node_sub (hA : v A < 1) (hB : v B < 1) (hAB : v A ≤ v B) (hB0 : B ≠ 0) {x₁ y₁ x₂ y₂ : K}
    {h₁ : (Cv A B).toAffine.Nonsingular x₁ y₁} {h₂ : (Cv A B).toAffine.Nonsingular x₂ y₂} (l₁ : v x₁ < 1) (l₂ : v x₂ < 1)
    (h : Cl v y₁ (y₁ + x₁) y₂ (y₂ + x₂)) : E0 v (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ : Pt (Cv A B)) := by
  have e₁ := eqn h₁.1
  have e₂ := eqn h₂.1
  obtain ⟨a₁, b₁⟩ := node_val hA hB e₁ l₁
  rw [sub_eq_add_neg, Point.neg_some]
  have hneg : (Cv A B).toAffine.negY x₂ y₂ = -(y₂ + x₂) := by
    simp only [Affine.negY, show (Cv A B).toAffine.a₁ = 1 from rfl, show (Cv A B).toAffine.a₃ = 0 from rfl]; ring
  by_cases c : x₁ = x₂ ∧ y₁ = (Cv A B).toAffine.negY x₂ ((Cv A B).toAffine.negY x₂ y₂)
  · rw [Point.add_of_Y_eq c.1 c.2]
    exact nonsingularReduction_zero v
  rw [Point.add_some c]
  refine nonsingularReduction_of_slope rfl rfl l₁ l₂ ?_
  by_cases hx : x₁ = x₂
  · subst hx
    have hyn : y₁ ≠ y₂ := fun e => c ⟨rfl, by rw [Affine.negY_negY]; exact e⟩
    have hy := (Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl).resolve_left hyn
    have hy' : (Cv A B).toAffine.negY x₁ y₂ = y₁ := hy.symm
    have hdn : y₁ ≠ (Cv A B).toAffine.negY x₁ ((Cv A B).toAffine.negY x₁ y₂) := fun e => c ⟨rfl, e⟩
    have hy2 : y₂ = -(y₁ + x₁) := by rw [hneg] at hy; linear_combination hy
    have d0 : y₁ - (Cv A B).toAffine.negY x₁ y₁ ≠ 0 := fun e => hyn (by
      have := congrArg ((Cv A B).toAffine.negY x₁) (hy.symm.trans (sub_eq_zero.1 e))
      rw [Affine.negY_negY, Affine.negY_negY] at this
      exact this.symm)
    rw [Affine.slope_of_Y_ne rfl hdn]
    have hq : v y₁ = v (y₁ + x₁) := by
      subst hy2
      simp only [Cl, Valuation.map_neg, show -(y₁ + x₁) + x₁ = -y₁ by ring] at h
      rcases h with ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g, -⟩
      · exact absurd g1 (not_lt.2 g2.le)
      · exact absurd g1 (not_lt.2 g2.le)
      · exact g
    have t := tw hAB hB0 e₁ a₁ hq
    have hD : y₁ - (Cv A B).toAffine.negY x₁ y₁ = 2 * y₁ + x₁ := by
      simp only [Affine.negY, show (Cv A B).toAffine.a₁ = 1 from rfl, show (Cv A B).toAffine.a₃ = 0 from rfl]; ring
    rw [hD] at d0 ⊢
    have hN : 3 * x₁ ^ 2 + 2 * (Cv A B).toAffine.a₂ * x₁ + (Cv A B).toAffine.a₄ - (Cv A B).toAffine.a₁ * y₁ =
        -y₁ + (3 * x₁ ^ 2 + A) := by
      simp only [show (Cv A B).toAffine.a₁ = 1 from rfl, show (Cv A B).toAffine.a₂ = 0 from rfl,
        show (Cv A B).toAffine.a₄ = A from rfl]; ring
    have eS : (-y₁ + (3 * x₁ ^ 2 + A)) / (2 * y₁ + x₁) + 1 = ((y₁ + x₁) + (3 * x₁ ^ 2 + A)) / (2 * y₁ + x₁) := by
      rw [div_add_one d0]; congr 1; ring
    have vN : v (-y₁ + (3 * x₁ ^ 2 + A)) = v y₁ := by
      rw [Valuation.map_add_eq_of_lt_left v (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have vM : v ((y₁ + x₁) + (3 * x₁ ^ 2 + A)) = v y₁ := by
      rw [Valuation.map_add_eq_of_lt_left v (hq ▸ t)]; exact hq.symm
    rw [hN, eS, map_div₀, map_div₀, vN, vM]
  · rw [Affine.slope_of_X_ne hx, hneg]
    have d0 : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    have e : (y₁ - -(y₂ + x₂)) / (x₁ - x₂) + 1 = ((y₁ + x₁) + y₂) / (x₁ - x₂) := by field_simp; ring
    rw [e, map_div₀, map_div₀, sub_neg_eq_add]
    congr 1
    exact nn hAB hB0 rfl rfl e₁ e₂ a₁ b₁ h
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {O : ValuationSubring Qb} {P : Ideal Zb}

theorem v_mono (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {g : G} (hg : g ∈ Dec P) {u w : Qb} (h : O.valuation u ≤ O.valuation w) :
    O.valuation (g u) ≤ O.valuation (g w) := by
  rcases eq_or_ne w 0 with rfl | w0
  · have : u = 0 := by simpa using h
    simp [this]
  have w1 : O.valuation w ≠ 0 := (map_ne_zero _).2 w0
  have m : u / w ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
  have c : IsValuationRingOf O (g • P) := by rw [show g • P = P from hg]; exact hO
  have := (O.valuation_le_one_iff _).2 ((GoodReductionValuationRing.smul_mem_valuationSubring_iff hP hO c).2 m)
  rw [map_div₀, map_div₀] at this
  have g0 : O.valuation (g w) ≠ 0 := (map_ne_zero _).2 (by simpa using w0)
  exact (div_le_one₀ (zero_lt_iff.2 g0)).1 this

theorem v_g (hP : P.IsMaximal) (hO : IsValuationRingOf O P) {g : G} (hg : g ∈ Dec P) (x : Qb) : O.valuation (g x) = O.valuation x := by
  have hi : g⁻¹ ∈ Dec P := inv_mem hg
  have cn : ∀ a, g⁻¹ (g a) = a := fun a => g.symm_apply_apply a
  have st : ∀ {u w : Qb}, O.valuation u < O.valuation w → O.valuation (g u) < O.valuation (g w) := fun {u w} h => by
    by_contra c
    have := v_mono hP hO hi (not_lt.1 c)
    rw [cn, cn] at this
    exact absurd h (not_lt.2 this)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨m, m0, hm⟩ : ∃ m : ℕ, 0 < m ∧ (g ^ m) x = x := by
    have fin : Finite ((minpoly ℚ x).rootSet Qb) := (Polynomial.rootSet_finite _ _).to_subtype
    have mem : ∀ n : ℕ, (g ^ n) x ∈ (minpoly ℚ x).rootSet Qb := fun n => by
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hx, ?_⟩
      rw [show (g ^ n) x = ((g ^ n : G) : Qb →ₐ[ℚ] Qb) x from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_, mem n⟩ : (minpoly ℚ x).rootSet Qb))
    have e' : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨b - a, by omega, (g ^ a).injective ?_⟩
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, e']
    · refine ⟨a - b, by omega, (g ^ b).injective ?_⟩
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, e']
  have sp : ∀ n : ℕ, (g ^ (n + 1 + 1)) x = g ((g ^ (n + 1)) x) := fun n => by rw [pow_succ' g (n + 1)]; rfl
  rcases lt_trichotomy (O.valuation (g x)) (O.valuation x) with h | h | h
  · have : ∀ n : ℕ, O.valuation ((g ^ (n + 1)) x) < O.valuation x := fun n => by
      induction n with
      | zero => simpa using h
      | succ n ih => rw [sp]; exact (st ih).trans h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact absurd (this n) (by rw [show n + 1 = n.succ from rfl, hm]; exact lt_irrefl _)
  · exact h
  · have : ∀ n : ℕ, O.valuation x < O.valuation ((g ^ (n + 1)) x) := fun n => by
      induction n with
      | zero => simpa using h
      | succ n ih => rw [sp]; exact h.trans (st ih)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact absurd (this n) (by rw [show n + 1 = n.succ from rfl, hm]; exact lt_irrefl _)

def pv (N : Type) [Field N] [NumberField N] [Algebra N Qb] (P : Ideal Zb) [P.IsMaximal] : HeightOneSpectrum (𝓞 N) :=
  ⟨P.under (𝓞 N), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under _ P) (RingOfIntegers.not_isField N)⟩

theorem comap_valuation_isEquiv_pv (N : Type) [Field N] [NumberField N] [Algebra N Qb] [P.IsMaximal] (hO : IsValuationRingOf O P) :
    (O.valuation.comap (algebraMap N Qb)).IsEquiv ((pv N P).valuation N) :=
  LocalGoodReductionComparison.eqv _ (algebraMap N Qb) hO fun x z e => by
    have : z = algebraMap (𝓞 N) Zb x := Subtype.ext e
    rw [this]; rfl

theorem disc (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hO : IsValuationRingOf O P) : ∃ π₀ : Qb, π₀ ≠ 0 ∧ O.valuation π₀ < 1 ∧
    ∀ z : Qb, z ≠ 0 → (∀ g ∈ Ine P ⊓ Gal k, g z = z) → ∃ m : ℤ, O.valuation z = O.valuation π₀ ^ m := by
  have nf : NumberField k := NumberField.mk
  have := hP
  obtain ⟨π, hπ⟩ := (pv k P).valuation_exists_uniformizer k
  have e0 := comap_valuation_isEquiv_pv k hO
  have π0 : π ≠ 0 := fun h => by
    rw [h, _root_.map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  refine ⟨algebraMap k Qb π, by simpa using π0, e0.lt_one_iff_lt_one.2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num), fun z z0 hz => ?_⟩
  have fdk : FiniteDimensional k (IntermediateField.adjoin k {z}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : FiniteDimensional ℚ (IntermediateField.adjoin k {z}) := Module.Finite.trans k _
  have nfN : NumberField (IntermediateField.adjoin k {z}) := NumberField.mk
  have hle : Ine P ⊓ GaloisFixingSubgroupOfAlgebra k ≤ GaloisFixingSubgroupOfAlgebra (IntermediateField.adjoin k {z}) := fun g hg y => by
    rw [galoisFixingSubgroupOfAlgebra_eq_gal] at hg
    obtain ⟨y, hy⟩ := y
    show g y = y
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hz g hg
    | algebraMap x => exact hg.2 x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  have hd := (dict k (IntermediateField.adjoin k {z}) P).1.2 hle
  have lo : (pv (IntermediateField.adjoin k {z}) P).asIdeal.LiesOver (pv k P).asIdeal := ⟨by
    show P.under (𝓞 k) = (P.under (𝓞 (IntermediateField.adjoin k {z}))).under (𝓞 k)
    rw [Ideal.under_under]⟩
  have e1 : (pv k P).asIdeal.ramificationIdx' (pv (IntermediateField.adjoin k {z}) P).asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (pv k P).ne_bot]; exact hd
  have hv := HeightOneSpectrum.valuation_liesOver (IntermediateField.adjoin k {z}) (pv k P) (pv (IntermediateField.adjoin k {z}) P) π
  rw [e1, pow_one, hπ] at hv
  have e2 := comap_valuation_isEquiv_pv (IntermediateField.adjoin k {z}) hO
  let zN : IntermediateField.adjoin k {z} := ⟨z, IntermediateField.mem_adjoin_simple_self k z⟩
  let πN : IntermediateField.adjoin k {z} := algebraMap k _ π
  have zN0 : zN ≠ 0 := fun h => z0 (congrArg Subtype.val h)
  have πN0 : πN ≠ 0 := by simpa [πN] using π0
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (pv (IntermediateField.adjoin k {z}) P).valuation _ zN = WithZero.exp c :=
    ⟨_, (WithZero.exp_log ((map_ne_zero _).2 zN0)).symm⟩
  have h1 : (pv (IntermediateField.adjoin k {z}) P).valuation _ (zN * πN ^ c) = 1 := by
    rw [map_mul, map_zpow₀, hc, ← hv, ← WithZero.exp_zsmul, ← WithZero.exp_add]; simp
  have h2 := e2.eq_one_iff_eq_one.2 h1
  simp only [Valuation.comap_apply, map_mul, map_zpow₀] at h2
  have e3 : algebraMap (IntermediateField.adjoin k {z}) Qb zN = z := rfl
  have e4 : algebraMap (IntermediateField.adjoin k {z}) Qb πN = algebraMap k Qb π := rfl
  rw [e3, e4] at h2
  exact ⟨-c, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h2⟩
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
structure Hy (O : ValuationSubring Qb) (A B : Qb) (l : ℕ) : Prop where
  hA : O.valuation A < 1
  hB : O.valuation B < 1
  hAB : O.valuation A ≤ O.valuation B
  hB0 : B ≠ 0
  hl : O.valuation (l : Qb) = 1
  l1 : l.Prime
variable {O : ValuationSubring Qb} {A B : Qb} {l : ℕ}
def R (O : ValuationSubring Qb) (Q : Pt (Cv A B)) (ζ : Qb) : Prop := O.valuation (cc Q - ζ) < 1

lemma Hy.nat (h : Hy O A B l) (n : ℕ) : O.valuation ((l ^ n : ℕ) : Qb) = 1 := by
  push_cast; rw [map_pow, h.hl, one_pow]
lemma valuation_rootOfUnity_eq_one {ζ : Qb} {N : ℕ} (hN : N ≠ 0) (h : ζ ^ N = 1) : O.valuation ζ = 1 := by
  have := congrArg O.valuation h
  rw [map_pow, map_one] at this
  by_contra c
  rcases lt_or_gt_of_ne c with d | d
  · exact absurd this (pow_lt_one₀ zero_le d hN).ne
  · exact absurd this (one_lt_pow₀ d hN).ne'

lemma R_add (h : Hy O A B l) {Q Q' : Pt (Cv A B)} {ζ ζ' : Qb} (e : E0 O.valuation Q) (e' : E0 O.valuation Q') (hζ : O.valuation ζ' = 1)
    (r : R O Q ζ) (r' : R O Q' ζ') : R O (Q + Q') (ζ * ζ') := by
  have a := cc_add h.hA h.hB e e'
  have u := cc_one h.hA h.hB e
  have : cc (Q + Q') - ζ * ζ' = (cc (Q + Q') - cc Q * cc Q') + cc Q * (cc Q' - ζ') + (cc Q - ζ) * ζ' := by ring
  rw [R, this]
  refine O.valuation.map_add_lt (O.valuation.map_add_lt a ?_) ?_
  · rw [map_mul, u, one_mul]; exact r'
  · rw [map_mul, hζ, mul_one]; exact r

lemma nonsingularReduction_nsmul (h : Hy O A B l) {Q : Pt (Cv A B)} (e : E0 O.valuation Q) (n : ℕ) : E0 O.valuation (n • Q) := by
  induction n with
  | zero => simpa using nonsingularReduction_zero O.valuation
  | succ n ih => rw [succ_nsmul]; exact (nonsingularReduction_add_sub O.valuation (ib h.hA h.hB) ih e).1

lemma R_nsmul (h : Hy O A B l) {Q : Pt (Cv A B)} {ζ : Qb} (e : E0 O.valuation Q) (hζ : O.valuation ζ = 1) (r : R O Q ζ) (n : ℕ) :
    R O (n • Q) (ζ ^ n) := by
  induction n with
  | zero => simp [R, cc_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact R_add h (nonsingularReduction_nsmul h e n) e hζ ih r

lemma R_sub (h : Hy O A B l) {Q Q' : Pt (Cv A B)} {ζ : Qb} (e : E0 O.valuation Q) (e' : E0 O.valuation Q') (r : R O Q ζ) (r' : R O Q' ζ) :
    E1 O.valuation (Q - Q') := by
  have ed := (nonsingularReduction_add_sub O.valuation (ib h.hA h.hB) e e').2
  refine (cc_ker h.hA h.hB ed).1 ?_
  have a := cc_add h.hA h.hB ed e'
  rw [sub_add_cancel] at a
  have u := cc_one h.hA h.hB e'
  have : cc Q' * (cc (Q - Q') - 1) = -(cc Q - cc (Q - Q') * cc Q') + (cc Q - ζ) - (cc Q' - ζ) := by ring
  have c : O.valuation (cc Q' * (cc (Q - Q') - 1)) < 1 := by
    rw [this]
    exact Valuation.map_sub_lt _ (O.valuation.map_add_lt (by rwa [Valuation.map_neg]) r) r'
  rwa [map_mul, u, one_mul] at c

lemma eq_zero_of_kernel_torsion (h : Hy O A B l) {Q : Pt (Cv A B)} (e : E1 O.valuation Q) {n : ℕ} (t : l ^ n • Q = 0) : Q = 0 :=
  tor_E1 O.valuation (ib h.hA h.hB) e (h.nat n) t

lemma R_inj (h : Hy O A B l) {Q Q' : Pt (Cv A B)} {ζ : Qb} (e : E0 O.valuation Q) (e' : E0 O.valuation Q') (r : R O Q ζ) (r' : R O Q' ζ)
    {n : ℕ} (t : l ^ n • Q = 0) (t' : l ^ n • Q' = 0) : Q = Q' :=
  sub_eq_zero.1 (eq_zero_of_kernel_torsion h (R_sub h e e' r r') (by rw [smul_sub, t, t', sub_zero]))

lemma rootOfUnity_eq_of_valuation_sub_lt_one (h : Hy O A B l) {ζ ζ' : Qb} {n : ℕ} (e : ζ ^ l ^ n = 1) (e' : ζ' ^ l ^ n = 1) (d : O.valuation (ζ - ζ') < 1) : ζ = ζ' := by
  have n0 : l ^ n ≠ 0 := pow_ne_zero _ h.l1.ne_zero
  have u1 : O.valuation ζ = 1 := valuation_rootOfUnity_eq_one n0 e
  have z0 : ζ ≠ 0 := fun c => by rw [c, _root_.map_zero] at u1; exact zero_ne_one u1
  by_contra c
  set u := ζ' / ζ with hu
  have un : u ^ l ^ n = 1 := by rw [hu, div_pow, e, e', div_one]
  have uv : O.valuation u = 1 := valuation_rootOfUnity_eq_one n0 un
  have uc : u ≠ 1 := fun q => c (by rw [hu, div_eq_one_iff_eq z0] at q; exact q.symm)
  have ud : O.valuation (u - 1) < 1 := by
    have : u - 1 = -((ζ - ζ') / ζ) := by rw [hu]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, u1, div_one]; exact d
  have pw : ∀ i : ℕ, O.valuation (u ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show u ^ (i + 1) - 1 = u ^ i * (u - 1) + (u ^ i - 1) by ring]
      refine O.valuation.map_add_lt ?_ ih
      rw [map_mul, map_pow, uv, one_pow, one_mul]; exact ud
  have gs : ∑ i ∈ Finset.range (l ^ n), u ^ i = 0 := by
    have := mul_geom_sum u (l ^ n)
    rw [un, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 uc)
  have s1 : O.valuation (∑ i ∈ Finset.range (l ^ n), (u ^ i - 1)) < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ => pw i
  rw [Finset.sum_sub_distrib, gs] at s1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, Valuation.map_neg] at s1
  have := h.nat n
  push_cast at this s1
  exact absurd this s1.ne

lemma exists_rootOfUnity_reduction (h : Hy O A B l) {Q : Pt (Cv A B)} (e : E0 O.valuation Q) {n : ℕ} (t : l ^ n • Q = 0) :
    ∃ ζ : Qb, ζ ^ l ^ n = 1 ∧ R O Q ζ := by
  have n0 : l ^ n ≠ 0 := pow_ne_zero _ h.l1.ne_zero
  have u := cc_one h.hA h.hB e
  have r : R O Q (cc Q) := by simp [R]
  have rn := R_nsmul h e u r (l ^ n)
  rw [t, R, cc_zero, Valuation.map_sub_swap] at rn
  have sp : Polynomial.Splits (Polynomial.X ^ l ^ n - Polynomial.C (1 : Qb)) := IsAlgClosed.splits _
  have mon : (Polynomial.X ^ l ^ n - Polynomial.C (1 : Qb)).Monic := Polynomial.monic_X_pow_sub_C _ n0
  have fac := sp.eq_prod_roots_of_monic mon
  have ev := congrArg (Polynomial.eval (cc Q)) fac
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def] at ev
  rw [ev, map_multiset_prod] at rn
  by_contra c
  push Not at c
  refine absurd rn (not_lt.2 (Multiset.one_le_prod_of_one_le ?_))
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
  have : b' ^ l ^ n = 1 := by
    have := (Polynomial.mem_roots'.1 hb').2
    simpa [sub_eq_zero] using this
  have := c b' this
  simpa [R] using this
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {O : ValuationSubring Qb} {P : Ideal Zb} {A B : Qb} {l : ℕ} {g : G}

lemma curve_map_eq_of_fixed (a : g A = A) (b : g B = B) : (Cv A B).map (g : Qb →+* Qb) = Cv A B := by
  ext <;> simp [Cv, a, b]

lemma act_some (a : g A = A) (b : g B = B) (x y : Qb) (h : (Cv A B).toAffine.Nonsingular x y) :
    ∃ h', act (Cv A B) g (.some x y h) = .some (g x) (g y) h' := by
  have h' : (Cv A B).toAffine.Nonsingular (g x) (g y) := by
    have := (Affine.map_nonsingular (Cv A B).toAffine (g : Qb →+* Qb).injective x y).2 h
    rwa [show (Cv A B).toAffine.map (g : Qb →+* Qb) = Cv A B from curve_map_eq_of_fixed a b] at this
  exact ⟨h', dif_pos h'⟩
lemma act_zero : act (Cv A B) g 0 = 0 := rfl

lemma nonsingularReduction_act (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hg : g ∈ Dec P) (a : g A = A) (b : g B = B) {Q : Pt (Cv A B)} (e : E0 O.valuation Q) :
    E0 O.valuation (act _ g Q) := by
  rcases exPt _ Q with rfl | ⟨x, y, h, rfl⟩
  · exact nonsingularReduction_zero O.valuation
  obtain ⟨h', e'⟩ := act_some a b x y h
  rw [e', nonsingularReduction_some_iff, v_g hP hO hg]
  obtain ⟨c, d⟩ := nonsingularReduction_some_iff.1 e
  exact ⟨by simpa using c, d⟩

lemma cc_act (a : g A = A) (b : g B = B) (Q : Pt (Cv A B)) : cc (act _ g Q) = g (cc Q) := by
  rcases exPt _ Q with rfl | ⟨x, y, h, rfl⟩
  · simp [act_zero, cc_zero]
  obtain ⟨h', e'⟩ := act_some a b x y h
  rw [e']; simp [cc, map_div₀]

lemma R_act (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hg : g ∈ Dec P) (a : g A = A) (b : g B = B) {Q : Pt (Cv A B)} {ζ : Qb}
    (r : R O Q ζ) : R O (act _ g Q) (g ζ) := by
  rw [R, cc_act a b, ← map_sub, v_g hP hO hg]; exact r

def tp (O : ValuationSubring Qb) (a b : Qb) : Fin 3 :=
  if O.valuation a < O.valuation b then 0 else if O.valuation b < O.valuation a then 1 else 2
lemma tp0 {a b : Qb} (c : O.valuation a < O.valuation b) : tp O a b = 0 := if_pos c
lemma tp1 {a b : Qb} (c : O.valuation b < O.valuation a) : tp O a b = 1 := by rw [tp, if_neg (not_lt.2 c.le), if_pos c]
lemma tp2 {a b : Qb} (c : O.valuation a = O.valuation b) : tp O a b = 2 := by rw [tp, if_neg c.not_lt, if_neg c.symm.not_lt]
lemma Cl_of {a b a' b' : Qb} (h : tp O a b = tp O a' b') (m : max (O.valuation a) (O.valuation b) = max (O.valuation a') (O.valuation b')) : Cl O.valuation a b a' b' := by
  rcases lt_trichotomy (O.valuation a) (O.valuation b) with c | c | c <;> rcases lt_trichotomy (O.valuation a') (O.valuation b') with d | d | d
  · rw [max_eq_right c.le, max_eq_right d.le] at m; exact .inl ⟨c, d, m⟩
  · rw [tp0 c, tp2 d] at h; exact absurd h (by decide)
  · rw [tp0 c, tp1 d] at h; exact absurd h (by decide)
  · rw [tp2 c, tp0 d] at h; exact absurd h (by decide)
  · rw [← c, ← d, max_self, max_self] at m; exact .inr (.inr ⟨c, d, m⟩)
  · rw [tp2 c, tp1 d] at h; exact absurd h (by decide)
  · rw [tp1 c, tp0 d] at h; exact absurd h (by decide)
  · rw [tp1 c, tp2 d] at h; exact absurd h (by decide)
  · rw [max_eq_left c.le, max_eq_left d.le] at m; exact .inr (.inl ⟨c, d, m⟩)

theorem sub_act (h : Hy O A B l) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hg : g ∈ Dec P) (a : g A = A) (b : g B = B)
    (Q : Pt (Cv A B)) : E0 O.valuation (act _ g Q - Q) := by
  by_cases e : E0 O.valuation Q
  · exact (nonsingularReduction_add_sub O.valuation (ib h.hA h.hB) (nonsingularReduction_act hP hO hg a b e) e).2
  rcases exPt _ Q with rfl | ⟨x, y, hh, rfl⟩
  · exact absurd (nonsingularReduction_zero O.valuation) e
  obtain ⟨h', e'⟩ := act_some a b x y hh
  rw [e']
  have lx : O.valuation x < 1 := by
    by_contra c
    have x0 : x ≠ 0 := fun q => c (by rw [q, _root_.map_zero]; exact zero_lt_one)
    exact e (nonsingularReduction_some_iff.2 ⟨x0, not_lt.1 c⟩)
  refine node_sub h.hA h.hB h.hAB h.hB0 (by rwa [v_g hP hO hg]) lx (Cl_of ?_ ?_)
  · simp only [tp, ← map_add, v_g hP hO hg]
  · simp only [← map_add, v_g hP hO hg]
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {O : ValuationSubring Qb} {P : Ideal Zb} {A B : Qb} {l : ℕ} {g : G}

def yy {W : WeierstrassCurve Qb} : Pt W → Qb
  | .zero => 0
  | .some _ y _ => y
def HS (O : ValuationSubring Qb) (A B : Qb) (l n : ℕ) : Set (Pt (Cv A B)) := {Q | l ^ n • Q = 0 ∧ E0 O.valuation Q}
def PrimePowerTorsionSet (A B : Qb) (l n : ℕ) : Set (Pt (Cv A B)) := {Q | l ^ n • Q = 0}

lemma torsion_finite_and_ncard (h1 : T.N1) (hΔ : (Cv A B).Δ ≠ 0) (hl : l.Prime) (n : ℕ) : (PrimePowerTorsionSet A B l n).Finite ∧
    (PrimePowerTorsionSet A B l n).ncard = (l ^ n) ^ 2 := by
  have := h1 Qb (Cv A B) (l ^ n) hΔ (pow_ne_zero _ hl.ne_zero)
  have f : (PrimePowerTorsionSet A B l n).Finite := Set.finite_coe_iff.1 this.2.1
  exact ⟨f, by rw [← Nat.card_coe_set_eq]; exact this.2.2 (by exact_mod_cast pow_ne_zero _ hl.ne_zero)⟩

lemma HS_card (h : Hy O A B l) {n : ℕ} (hf : (HS O A B l n).Finite) : hf.toFinset.card ≤ l ^ n := by
  have n0 : 0 < l ^ n := pow_pos h.l1.pos n
  let φ : Pt (Cv A B) → Qb := fun Q => if c : ∃ ζ : Qb, ζ ^ l ^ n = 1 ∧ R O Q ζ then c.choose else 0
  have sp : ∀ Q ∈ HS O A B l n, φ Q ^ l ^ n = 1 ∧ R O Q (φ Q) := fun Q q => by
    have c := exists_rootOfUnity_reduction h q.2 q.1
    simp only [φ, dif_pos c]
    exact c.choose_spec
  have c1 : hf.toFinset.card ≤ (Polynomial.nthRootsFinset (l ^ n) (1 : Qb)).card :=
    Finset.card_le_card_of_injOn φ (fun Q q => by
      have := sp Q (hf.mem_toFinset.1 q)
      exact (Polynomial.mem_nthRootsFinset n0 _).2 this.1)
      (fun Q q Q' q' e => by
        have q₁ := hf.mem_toFinset.1 q
        have q₂ := hf.mem_toFinset.1 q'
        exact R_inj h q₁.2 q₂.2 (sp Q q₁).2 (e ▸ (sp Q' q₂).2) q₁.1 q₂.1)
  refine c1.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

def ee (q m : O.ValueGroup) : ℤ := if c : ∃ e : ℤ, m = q ^ e then c.choose else 0
lemma eq_zpow_exponent {q m : O.ValueGroup} (c : ∃ e : ℤ, m = q ^ e) : m = q ^ ee q m := by
  rw [ee, dif_pos c]; exact c.choose_spec
def ind (O : ValuationSubring Qb) (q : O.ValueGroup) (Q : Pt (Cv A B)) : Option (Fin 3 × ℤ) :=
  if E0 O.valuation Q then none else
    some (tp O (yy Q) (yy Q + xc Q), ee q (max (O.valuation (yy Q)) (O.valuation (yy Q + xc Q))))

lemma valuation_lt_one_of_singularReduction {x y : Qb} {h : (Cv A B).toAffine.Nonsingular x y} (e : ¬ E0 O.valuation (.some x y h : Pt (Cv A B))) : O.valuation x < 1 := by
  by_contra c
  have x0 : x ≠ 0 := fun q => c (by rw [q, _root_.map_zero]; exact zero_lt_one)
  exact e (nonsingularReduction_some_iff.2 ⟨x0, not_lt.1 c⟩)

def TangentValueIsPower (q : O.ValueGroup) (Q : Pt (Cv A B)) : Prop := ∃ e : ℤ, max (O.valuation (yy Q)) (O.valuation (yy Q + xc Q)) = q ^ e

lemma ind_sub (h : Hy O A B l) {q : O.ValueGroup} {Q Q' : Pt (Cv A B)} (p : ¬ E0 O.valuation Q → TangentValueIsPower q Q)
    (p' : ¬ E0 O.valuation Q' → TangentValueIsPower q Q') (e : ind O q Q = ind O q Q') :
    E0 O.valuation (Q - Q') := by
  by_cases c : E0 O.valuation Q
  · by_cases c' : E0 O.valuation Q'
    · exact (nonsingularReduction_add_sub O.valuation (ib h.hA h.hB) c c').2
    · simp [ind, c, c'] at e
  by_cases c' : E0 O.valuation Q'
  · simp [ind, c, c'] at e
  simp only [ind, if_neg c, if_neg c', Option.some.injEq, Prod.mk.injEq] at e
  replace p := p c
  replace p' := p' c'
  rcases exPt _ Q with rfl | ⟨x, y, hh, rfl⟩
  · exact absurd (nonsingularReduction_zero O.valuation) c
  rcases exPt _ Q' with rfl | ⟨x', y', hh', rfl⟩
  · exact absurd (nonsingularReduction_zero O.valuation) c'
  refine node_sub h.hA h.hB h.hAB h.hB0 (valuation_lt_one_of_singularReduction c) (valuation_lt_one_of_singularReduction c') (Cl_of e.1 ?_)
  exact (eq_zpow_exponent p).trans ((congrArg _ e.2).trans (eq_zpow_exponent p').symm)

theorem ram (h1 : T.N1) (h : Hy O A B l) (hΔ : (Cv A B).Δ ≠ 0) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (K : Fld) [FiniteDimensional ℚ K]
    (hAK : A ∈ K) (hBK : B ∈ K) (hfix : ∀ g ∈ Ine P ⊓ Gal K, ∀ (n : ℕ) (Q : Pt (Cv A B)), l ^ n • Q = 0 → act _ g Q = Q) : False := by
  obtain ⟨π₀, p0, p1, hd⟩ := disc K hP hO
  obtain ⟨q, hq⟩ : ∃ q, q = O.valuation π₀ := ⟨_, rfl⟩
  rw [← hq] at p1 hd
  have q0 : 0 < q := zero_lt_iff.2 (by rw [hq]; exact (map_ne_zero _).2 p0)
  have fixA : ∀ g ∈ Ine P ⊓ Gal K, g A = A := fun g hg => hg.2 ⟨A, hAK⟩
  have fixB : ∀ g ∈ Ine P ⊓ Gal K, g B = B := fun g hg => hg.2 ⟨B, hBK⟩
  obtain ⟨c, hc⟩ := hd B h.hB0 fixB
  have fx : ∀ (n : ℕ) (x y : Qb) (hh : (Cv A B).toAffine.Nonsingular x y), l ^ n • (Point.some x y hh : Pt (Cv A B)) = 0 →
      ∀ g ∈ Ine P ⊓ Gal K, g x = x ∧ g y = y := fun n x y hh t g hg => by
    obtain ⟨h', e⟩ := act_some (fixA g hg) (fixB g hg) x y hh
    have := hfix g hg n _ t
    rw [e] at this
    simpa using this
  have key : ∀ (n : ℕ) (Q : Pt (Cv A B)), l ^ n • Q = 0 → ¬ E0 O.valuation Q →
      TangentValueIsPower q Q ∧ 0 ≤ ee q (max (O.valuation (yy Q)) (O.valuation (yy Q + xc Q))) ∧ ee q (max (O.valuation (yy Q)) (O.valuation (yy Q + xc Q))) ≤ c := fun n Q t e => by
    rcases exPt _ Q with rfl | ⟨x, y, hh, rfl⟩
    · exact absurd (nonsingularReduction_zero O.valuation) e
    obtain ⟨gx, gy⟩ : (∀ g ∈ Ine P ⊓ Gal K, g x = x) ∧ ∀ g ∈ Ine P ⊓ Gal K, g y = y :=
      ⟨fun g hg => (fx n x y hh t g hg).1, fun g hg => (fx n x y hh t g hg).2⟩
    obtain ⟨l₁, l₂⟩ := node_val h.hA h.hB (eqn hh.1) (valuation_lt_one_of_singularReduction e)
    have ml : max (O.valuation y) (O.valuation (y + x)) < 1 := max_lt l₁ l₂
    have bd := node_bd h.hAB h.hB0 (eqn hh.1) ml (le_max_left _ _) (le_max_right _ _)
    have m0 : max (O.valuation y) (O.valuation (y + x)) ≠ 0 := fun z => h.hB0 (by simpa [z] using bd)
    have ex : ∃ e : ℤ, max (O.valuation y) (O.valuation (y + x)) = q ^ e := by
      rcases le_total (O.valuation y) (O.valuation (y + x)) with d | d
      · rw [max_eq_right d] at m0 ⊢
        exact hd _ (fun z => m0 (by rw [z, _root_.map_zero])) fun g hg => by rw [map_add, gx g hg, gy g hg]
      · rw [max_eq_left d] at m0 ⊢
        exact hd _ (fun z => m0 (by rw [z, _root_.map_zero])) gy
    have sp := eq_zpow_exponent ex
    have hn : 0 ≤ ee q (max (O.valuation y) (O.valuation (y + x))) := by
      rw [sp] at ml
      by_contra d
      rw [not_le] at d
      have := (zpow_le_zpow_iff_right_of_lt_one₀ q0 p1).2 d.le
      rw [zpow_zero] at this
      exact absurd ml (not_lt.2 this)
    refine ⟨ex, hn, ?_⟩
    show ee q (max (O.valuation y) (O.valuation (y + x))) ≤ c
    rw [hc, sp, ← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ q0 p1] at bd
    push_cast at bd
    omega
  have bound : ∀ n : ℕ, l ^ n ≤ (Finset.insertNone ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.Icc 0 c)).card := fun n => by
    obtain ⟨fin, cd⟩ := torsion_finite_and_ncard h1 hΔ h.l1 n
    have hf : (HS O A B l n).Finite := fin.subset fun _ q => q.1
    have c2 := HS_card h hf
    have c3 : fin.toFinset.card ≤ l ^ n * (Finset.insertNone ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.Icc 0 c)).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := ind O q) (fun Q hQ => ?_) (l ^ n) fun b _ => ?_
      · have t := fin.mem_toFinset.1 hQ
        by_cases e : E0 O.valuation Q
        · simp [ind, e]
        · obtain ⟨-, k1, k2⟩ := key n Q t e
          simp only [ind, if_neg e, Finset.some_mem_insertNone, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
          exact ⟨k1, k2⟩
      · by_cases ex : ∃ Q₀ ∈ fin.toFinset, ind O q Q₀ = b
        · obtain ⟨Q₀, q₀, rfl⟩ := ex
          have t₀ := fin.mem_toFinset.1 q₀
          refine (Finset.card_le_card_of_injOn (fun Q => Q - Q₀) (fun Q hQ => ?_) (fun a _ b _ e => sub_left_injective e)).trans c2
          obtain ⟨q₁, q₂⟩ := Finset.mem_filter.1 hQ
          have t₁ := fin.mem_toFinset.1 q₁
          refine hf.mem_toFinset.2 ⟨?_, ind_sub h (fun c => (key n _ t₁ c).1) (fun c => (key n _ t₀ c).1) q₂⟩
          show l ^ n • (Q - Q₀) = 0
          rw [smul_sub, show l ^ n • Q = 0 from t₁, show l ^ n • Q₀ = 0 from t₀, sub_zero]
        · have : Finset.filter (fun a => ind O q a = b) fin.toFinset = ∅ :=
            Finset.filter_eq_empty_iff.2 fun Q hQ e => ex ⟨Q, hQ, e⟩
          rw [this]; simp
    rw [← Set.ncard_eq_toFinset_card _ fin, cd, sq] at c3
    exact Nat.le_of_mul_le_mul_left c3 (pow_pos h.l1.pos n)
  exact absurd (bound _) (not_le.2 (Nat.lt_pow_self h.l1.one_lt))
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
variable {O : ValuationSubring Qb} {P : Ideal Zb} {A B : Qb} {l : ℕ} {g : G}

lemma act_add (hP : T.PointMapAdditive) (a : g A = A) (b : g B = B) (Q Q' : Pt (Cv A B)) :
    act _ g (Q + Q') = act _ g Q + act _ g Q' :=
  (((hP Qb Qb (Cv A B)).1 (g : Qb →+* Qb) _ (curve_map_eq_of_fixed a b).symm).2.1 Q Q')
lemma act_nsmul (hP : T.PointMapAdditive) (a : g A = A) (b : g B = B) (Q : Pt (Cv A B)) (n : ℕ) : act _ g (n • Q) = n • act _ g Q := by
  induction n with
  | zero => simp [act_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, act_add hP a b, ih]

theorem ex_ord (hP' : T.PointMapAdditive) (h1 : T.N1) (h : Hy O A B l) (hΔ : (Cv A B).Δ ≠ 0) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (k : Fld)
    [FiniteDimensional ℚ k] (hAk : A ∈ k) (hBk : B ∈ k) (b : ℕ) : ∃ Q : Pt (Cv A B), l ^ (b + 1) • Q = 0 ∧ E0 O.valuation Q ∧ l ^ b • Q ≠ 0 := by
  by_contra c
  push Not at c
  have all : ∀ (n : ℕ) (Q : Pt (Cv A B)), l ^ n • Q = 0 → E0 O.valuation Q → l ^ b • Q = 0 := fun n => by
    induction n with
    | zero => intro Q t _; rw [show Q = 0 by simpa using t, smul_zero]
    | succ n ih =>
      intro Q t e
      have t' : l ^ n • (l • Q) = 0 := by rw [← mul_smul, ← pow_succ]; exact t
      have := ih _ t' (nonsingularReduction_nsmul h e l)
      exact c Q (by rw [pow_succ, mul_smul]; exact this) e
  refine ram h1 h hΔ hP hO k hAk hBk fun g hg n T t => ?_
  have a : g A = A := hg.2 ⟨A, hAk⟩
  have bb : g B = B := hg.2 ⟨B, hBk⟩
  obtain ⟨T', rfl⟩ := (h1 Qb (Cv A B) (l ^ b) hΔ (pow_ne_zero _ h.l1.ne_zero)).1 T
  have t' : l ^ (n + b) • T' = 0 := by rw [pow_add, mul_smul]; exact t
  have tt : l ^ (n + b) • act _ g T' = 0 := by rw [← act_nsmul hP' a bb, t', act_zero]
  have e := sub_act h hP hO (Ideal.inertia_le_stabilizer P hg.1) a bb T'
  have := all (n + b) _ (by rw [smul_sub, tt, t', sub_zero]) e
  rw [smul_sub, sub_eq_zero] at this
  rw [act_nsmul hP' a bb, this]

lemma ex_zeta (hl : l.Prime) : ∃ ζ : ℕ → Qb, ζ 0 = 1 ∧ (∀ n, ζ (n + 1) ^ l = ζ n) ∧ ζ 1 ≠ 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ₁, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have : ∀ x : Qb, ∃ y, y ^ l = x := fun x => IsAlgClosed.exists_pow_nat_eq x hl.pos
  choose r hr using this
  let s : ℕ → Qb := fun n => Nat.rec ζ₁ (fun _ y => r y) n
  refine ⟨fun n => Nat.casesOn n 1 s, rfl, fun n => ?_, hζ.ne_one hl.one_lt⟩
  cases n with
  | zero => exact hζ.pow_eq_one
  | succ n => exact hr _

theorem line [Fact l.Prime] (hP' : T.PointMapAdditive) (h1 : T.N1) (h : Hy O A B l) (hΔ : (Cv A B).Δ ≠ 0) (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (k : Fld)
    [FiniteDimensional ℚ k] (hAk : A ∈ k) (hBk : B ∈ k) : ∃ Y : ℕ → Pt (Cv A B), Y 0 = 0 ∧ (∀ n, l • Y (n + 1) = Y n) ∧ Y 1 ≠ 0 ∧
      ∀ g ∈ loc k P, ∀ n, act _ g (Y n) = (PadicInt.toZModPow n (ez l g : ℤ_[l])).val • Y n := by
  obtain ⟨ζ, z0, zs, z1⟩ := ex_zeta h.l1
  have n0 : ∀ n, l ^ n ≠ 0 := fun n => pow_ne_zero _ h.l1.ne_zero
  have zp : ∀ n, ζ n ^ l ^ n = 1 := fun n => by
    induction n with
    | zero => simpa using z0
    | succ n ih => rw [pow_succ', pow_mul, zs, ih]
  have hY : ∀ n, ∃ Y : Pt (Cv A B), l ^ n • Y = 0 ∧ E0 O.valuation Y ∧ R O Y (ζ n) := fun n => by
    cases n with
    | zero => exact ⟨0, by simp, nonsingularReduction_zero O.valuation, by simp [R, cc_zero, z0]⟩
    | succ b =>
      obtain ⟨Q, t, e, c⟩ := ex_ord hP' h1 h hΔ hP hO k hAk hBk b
      obtain ⟨ξ, x1, r⟩ := exists_rootOfUnity_reduction h e t
      have xv : O.valuation ξ = 1 := valuation_rootOfUnity_eq_one (n0 _) x1
      have nt : ¬ ξ ^ l ^ b = 1 := fun q => c (by
        have r' := R_nsmul h e xv r (l ^ b)
        rw [q] at r'
        have ee' := nonsingularReduction_nsmul h e (l ^ b)
        exact eq_zero_of_kernel_torsion (n := 1) h ((cc_ker h.hA h.hB ee').1 r') (by rw [pow_one, ← mul_smul, ← pow_succ']; exact t))
      have pr : IsPrimitiveRoot ξ (l ^ (b + 1)) := by
        rw [← orderOf_eq_prime_pow nt x1]
        exact IsPrimitiveRoot.orderOf ξ
      obtain ⟨j, -, hj⟩ := pr.eq_pow_of_pow_eq_one (zp (b + 1))
      exact ⟨j • Q, by rw [smul_comm, t, smul_zero], nonsingularReduction_nsmul h e j, hj ▸ R_nsmul h e xv r j⟩
  choose Y t e r using hY
  have yv : ∀ n, O.valuation (ζ n) = 1 := fun n => valuation_rootOfUnity_eq_one (n0 n) (zp n)
  refine ⟨Y, by simpa using t 0, fun n => ?_, fun c => ?_, fun g hg n => ?_⟩
  · refine R_inj h (nonsingularReduction_nsmul h (e _) l) (e n) ?_ (r n) (n := n) ?_ (t n)
    · rw [← zs]; exact R_nsmul h (e _) (yv _) (r _) l
    · rw [← mul_smul, ← pow_succ]; exact t _
  · have := r 1
    rw [c, R, cc_zero] at this
    exact z1 (rootOfUnity_eq_of_valuation_sub_lt_one (ζ' := 1) (n := 1) h (zp 1) (one_pow _) (by rwa [Valuation.map_sub_swap]))
  · have a : g A = A := hg.2 ⟨A, hAk⟩
    have b : g B = B := hg.2 ⟨B, hBk⟩
    have hd : g ∈ Dec P := hg.1
    have sp := cyclotomicCharacter.spec (L := Qb) l g.toRingEquiv (ζ n) (zp n)
    refine R_inj h (nonsingularReduction_act hP hO hd a b (e n)) (nonsingularReduction_nsmul h (e n) _) (R_act hP hO hd a b (r n)) ?_ (n := n) ?_ ?_
    · have e3 : g (ζ n) = ζ n ^ (PadicInt.toZModPow n (ez l g : ℤ_[l])).val := sp
      rw [e3]; exact R_nsmul h (e n) (yv n) (r n) _
    · rw [← act_nsmul hP' a b, t, act_zero]
    · rw [smul_comm, t, smul_zero]
end TotallyRealModularity.FormalGroupBadReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FormalGroupBadReduction
section
variable {F : Type} [Field F] [CharZero F]
def TwistedParameterCurve (d t : F) : WeierstrassCurve F := ⟨1, d, 0, -36 * t * (1 + 4 * d) ^ 2, -t * (1 + 4 * d) ^ 3⟩
lemma Vd_c4_eq (d t : F) : (TwistedParameterCurve d t).c₄ = (1 + 4 * d) ^ 2 * (1 + 1728 * t) := by
  simp only [c₄, b₂, b₄, TwistedParameterCurve]; ring
lemma Vd_c6_eq (d t : F) : (TwistedParameterCurve d t).c₆ = -(1 + 4 * d) ^ 3 * (1 + 1728 * t) := by
  simp only [c₆, b₂, b₄, b₆, TwistedParameterCurve]; ring
lemma Vd_discriminant_eq (d t : F) : (TwistedParameterCurve d t).Δ = (1 + 4 * d) ^ 6 * t * (1 + 1728 * t) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈, TwistedParameterCurve]; ring
lemma curveFamily_zero_eq (t : F) : TwistedParameterCurve 0 t = Cv (-36 * t) (-t) := by simp [TwistedParameterCurve, Cv]

def VariableChangeToTwistedCurve (W : WeierstrassCurve F) (u : Fˣ) (d : F) : VariableChange F :=
  ⟨u, ((u : F) ^ 2 * (1 + 4 * d) - W.b₂) / 12, ((u : F) - W.a₁) / 2,
    -(W.a₃ + ((u : F) ^ 2 * (1 + 4 * d) - W.b₂) / 12 * W.a₁) / 2⟩

theorem twC (W : WeierstrassCurve F) (u : Fˣ) (d : F) (h4 : W.c₄ ≠ 0) (h6 : W.c₆ ≠ 0) (hD : 1 + 4 * d ≠ 0)
    (h : (u : F) ^ 2 * (1 + 4 * d) = -W.c₆ / W.c₄) : VariableChangeToTwistedCurve W u d • W = TwistedParameterCurve d (W.Δ / W.c₆ ^ 2) := by
  have u0 : (u : F) ≠ 0 := u.ne_zero
  have a1 : (VariableChangeToTwistedCurve W u d • W).a₁ = 1 := by
    simp only [variableChange_a₁, VariableChangeToTwistedCurve, Units.val_inv_eq_inv_val]
    field_simp; ring
  have a2 : (VariableChangeToTwistedCurve W u d • W).a₂ = d := by
    simp only [variableChange_a₂, VariableChangeToTwistedCurve, Units.val_inv_eq_inv_val, b₂]
    field_simp; ring
  have a3 : (VariableChangeToTwistedCurve W u d • W).a₃ = 0 := by
    simp only [variableChange_a₃, VariableChangeToTwistedCurve, Units.val_inv_eq_inv_val]
    field_simp; ring
  have e4 := variableChange_c₄ W (VariableChangeToTwistedCurve W u d)
  have e6 := variableChange_c₆ W (VariableChangeToTwistedCurve W u d)
  generalize hV : VariableChangeToTwistedCurve W u d • W = V at *
  have hCu : ((VariableChangeToTwistedCurve W u d).u : F) = u := rfl
  rw [Units.val_inv_eq_inv_val, hCu] at e4 e6
  have hrel := W.c_relation
  generalize W.c₄ = c at *
  generalize W.c₆ = e at *
  generalize W.Δ = Dl at *
  have hT : 1 + 1728 * (Dl / e ^ 2) = c ^ 3 / e ^ 2 := by
    field_simp; linear_combination hrel
  have c4V : V.c₄ = (1 + 4 * d) ^ 2 - 48 * V.a₄ := by simp only [c₄, b₂, b₄, a1, a2, a3]; ring
  have c6V : V.c₆ = -(1 + 4 * d) ^ 3 + 72 * (1 + 4 * d) * V.a₄ - 864 * V.a₆ := by simp only [c₆, b₂, b₄, b₆, a1, a2, a3]; ring
  have hu2 : (u : F) ^ 2 = -e / (c * (1 + 4 * d)) := by
    rw [eq_div_iff (mul_ne_zero h4 hD)]
    rw [eq_div_iff h4] at h
    linear_combination h
  have p4 : ((u : F)⁻¹) ^ 4 = (((u : F) ^ 2)⁻¹) ^ 2 := by rw [inv_pow, inv_pow, ← pow_mul]
  have p6 : ((u : F)⁻¹) ^ 6 = (((u : F) ^ 2)⁻¹) ^ 3 := by rw [inv_pow, inv_pow, ← pow_mul]
  have E4 : V.c₄ = (1 + 4 * d) ^ 2 * (c ^ 3 / e ^ 2) := by
    rw [e4, p4, hu2]; field_simp
  have E6 : V.c₆ = -(1 + 4 * d) ^ 3 * (c ^ 3 / e ^ 2) := by
    rw [e6, p6, hu2]; field_simp
  rw [← hT] at E4 E6
  have n48 : (48 : F) ≠ 0 := by norm_num
  have n864 : (864 : F) ≠ 0 := by norm_num
  have A4 : V.a₄ = -36 * (Dl / e ^ 2) * (1 + 4 * d) ^ 2 :=
    mul_left_cancel₀ n48 (by linear_combination c4V - E4)
  have A6 : V.a₆ = -(Dl / e ^ 2) * (1 + 4 * d) ^ 3 :=
    mul_left_cancel₀ n864 (by rw [A4] at c6V; linear_combination c6V - E6)
  exact WeierstrassCurve.ext a1 a2 a3 A4 A6
end

variable {g : G} {W : WeierstrassCurve Qb} {u : Qbˣ} {E : WeierstrassCurve Qb}

lemma some_eq {W : WeierstrassCurve Qb} {x y x' y' : Qb} (hx : x = x') (hy : y = y') {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} : (Point.some x y h : Pt W) = .some x' y' h' := by
  subst hx hy; rfl
lemma act_s (hW : W.map (g : Qb →+* Qb) = W) (x y : Qb) (h : W.toAffine.Nonsingular x y) :
    ∃ h', act W g (.some x y h) = .some (g x) (g y) h' := by
  have h' : W.toAffine.Nonsingular (g x) (g y) := by
    have := (Affine.map_nonsingular W.toAffine (g : Qb →+* Qb).injective x y).2 h
    rwa [show W.toAffine.map (g : Qb →+* Qb) = W from hW] at this
  exact ⟨h', dif_pos h'⟩
lemma fix_a (hW : W.map (g : Qb →+* Qb) = W) : g W.a₁ = W.a₁ ∧ g W.a₂ = W.a₂ ∧ g W.a₃ = W.a₃ ∧ g W.a₄ = W.a₄ ∧ g W.a₆ = W.a₆ :=
  ⟨congrArg a₁ hW, congrArg a₂ hW, congrArg a₃ hW, congrArg a₄ hW, congrArg a₆ hW⟩

theorem tw_act (hW : W.map (g : Qb →+* Qb) = W) (hγ : g ((u : Qb) ^ 2) = (u : Qb) ^ 2)
    (hE : E.map (g : Qb →+* Qb) = E) (e : Pt E ≃+ Pt W) 
    (he : ∀ x y h, ∃ h', e (.some x y h) = .some ((u : Qb) ^ 2 * x + (VariableChangeToTwistedCurve W u 0).r) ((u : Qb) ^ 3 * y + (u : Qb) ^ 2 * (VariableChangeToTwistedCurve W u 0).s * x + (VariableChangeToTwistedCurve W u 0).t) h')
    (Q : Pt E) : (g (u : Qb) = u → act W g (e Q) = e (act E g Q)) ∧ (g (u : Qb) = -u → act W g (e Q) = -e (act E g Q)) := by
  rcases exPt _ Q with rfl | ⟨x, y, h, rfl⟩
  · have z1 : act W g 0 = 0 := rfl
    have z2 : act E g 0 = 0 := rfl
    simp [z1, z2]
  obtain ⟨h₂, e₂⟩ := he x y h
  obtain ⟨h₃, e₃⟩ := act_s hW _ _ h₂
  obtain ⟨h₄, e₄⟩ := act_s hE x y h
  obtain ⟨h₅, e₅⟩ := he _ _ h₄
  rw [e₂, e₃, e₄, e₅]
  obtain ⟨g1, g2, g3, g4, g6⟩ := fix_a hW
  have gr : g (VariableChangeToTwistedCurve W u 0).r = (VariableChangeToTwistedCurve W u 0).r := by
    simp only [VariableChangeToTwistedCurve, mul_zero, add_zero, mul_one, map_div₀, map_sub, hγ, b₂, map_add, map_pow, map_mul, g1, g2, map_ofNat]
  have hs : (VariableChangeToTwistedCurve W u 0).s = ((u : Qb) - W.a₁) / 2 := rfl
  have ht : (VariableChangeToTwistedCurve W u 0).t = -(W.a₃ + (VariableChangeToTwistedCurve W u 0).r * W.a₁) / 2 := rfl
  have gt : g (VariableChangeToTwistedCurve W u 0).t = (VariableChangeToTwistedCurve W u 0).t := by
    rw [ht]; simp only [map_div₀, map_neg, map_add, map_mul, g1, g3, gr, map_ofNat]
  generalize (VariableChangeToTwistedCurve W u 0).r = r at *
  have gX : g ((u : Qb) ^ 2 * x + r) = (u : Qb) ^ 2 * g x + r := by rw [map_add, map_mul, hγ, gr]
  generalize ht' : (VariableChangeToTwistedCurve W u 0).t = t at *
  have gs : g (VariableChangeToTwistedCurve W u 0).s = (g (u : Qb) - W.a₁) / 2 := by
    rw [hs, map_div₀, map_sub, g1, map_ofNat]
  have gY : g ((u : Qb) ^ 3 * y + (u : Qb) ^ 2 * (VariableChangeToTwistedCurve W u 0).s * x + t) =
      g (u : Qb) ^ 3 * g y + (u : Qb) ^ 2 * ((g (u : Qb) - W.a₁) / 2) * g x + t := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, hγ, gs, gt]
  refine ⟨fun c => some_eq gX ?_, fun c => ?_⟩
  · rw [gY, c, hs]
  · rw [Point.neg_some]
    refine some_eq gX ?_
    rw [gY, c, hs, Affine.negY, ht]
    ring
end TotallyRealModularity.FormalGroupBadReduction
end
end
