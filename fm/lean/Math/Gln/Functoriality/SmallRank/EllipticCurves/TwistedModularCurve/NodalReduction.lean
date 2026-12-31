import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule EllipticTateModule.PointReductionHomomorphism
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.NodalReduction
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {W : WeierstrassCurve K}

theorem eqn (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {x y : K} (h : W.toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  have e := h.1
  rw [equation_iff] at e
  simp only [toAffine, h1, h3] at e
  linear_combination e

theorem sum (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {x y x' y' : K} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x' y') (hne : (Point.some x y h : Pt W) + Point.some x' y' h' ≠ 0) :
    ∃ m : K, m * (x - x') = y - y' ∧
      m * (y + y') = x ^ 2 + x * x' + x' ^ 2 + W.a₂ * (x + x') + W.a₄ ∧
      xc ((Point.some x y h : Pt W) + Point.some x' y' h') = m ^ 2 - W.a₂ - x - x' ∧
      yc ((Point.some x y h : Pt W) + Point.some x' y' h') = -(m * (m ^ 2 - W.a₂ - x - x' - x) + y) := by
  have hxy : ¬(x = x' ∧ y = W.toAffine.negY x' y') := fun g => hne (Point.add_of_Y_eq g.1 g.2)
  have e := eqn h1 h3 h
  have e' := eqn h1 h3 h'
  refine ⟨W.toAffine.slope x x' y y', ?_, ?_, ?_, ?_⟩
  · by_cases hx : x = x'
    · have := Y_eq_of_Y_ne h.1 h'.1 hx fun g => hxy ⟨hx, g⟩
      rw [hx, this]; ring
    · rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.2 hx)]
  · by_cases hx : x = x'
    · have hy : y ≠ W.toAffine.negY x' y' := fun g => hxy ⟨hx, g⟩
      have := Y_eq_of_Y_ne h.1 h'.1 hx hy
      rw [slope_of_Y_ne hx hy]
      subst hx this
      have h0 := sub_ne_zero.2 hy
      have h2 : y + y = y - W.toAffine.negY x y := by simp [negY, toAffine, h1, h3]
      rw [h2, div_mul_cancel₀ _ h0]
      simp only [toAffine, h1]; ring
    · rw [slope_of_X_ne hx, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 hx)]
      linear_combination e - e'
  · rw [Point.add_some hxy]
    simp only [xc, addX, toAffine, h1]; ring
  · rw [Point.add_some hxy]
    simp only [yc, addY, negY, negAddY, addX, toAffine, h1, h3]; ring

def fr (X Y : K') : K' := (Y - X) / (Y + X)

theorem par {X Y : K'} (hX : X ≠ 0) (e : Y ^ 2 = X ^ 3 + X ^ 2) : ∃ m, Y = m * X ∧ X = m ^ 2 - 1 := by
  refine ⟨Y / X, by field_simp, ?_⟩
  field_simp
  linear_combination -e

theorem fr_eq {X m : K'} (hX : X ≠ 0) : fr X (m * X) = (m - 1) / (m + 1) := by
  rw [fr, show m * X - X = (m - 1) * X by ring, show m * X + X = (m + 1) * X by ring,
    mul_div_mul_right _ _ hX]

theorem nodal {X Y X' Y' L : K'} (hX : X ≠ 0) (hX' : X' ≠ 0) (e : Y ^ 2 = X ^ 3 + X ^ 2)
    (e' : Y' ^ 2 = X' ^ 3 + X' ^ 2) (e1 : L * (X - X') = Y - Y')
    (e2 : L * (Y + Y') = X ^ 2 + X * X' + X' ^ 2 + 1 * (X + X') + 0) :
    X' * Y + X * Y' ≠ 0 ∧
      fr (L ^ 2 - 1 - X - X') (-(L * (L ^ 2 - 1 - X - X' - X) + Y)) = fr X Y * fr X' Y' := by
  obtain ⟨m, rfl, hm⟩ := par hX e
  obtain ⟨n, rfl, hn⟩ := par hX' e'
  have k : L * (m + n) = m ^ 2 + m * n + n ^ 2 - 1 := by
    by_cases g : m = n
    · subst g
      have : X' = X := by rw [hm, hn]
      subst this
      apply mul_right_cancel₀ hX
      linear_combination e2 + 3 * X' * hm
    · apply mul_right_cancel₀ (sub_ne_zero.2 g)
      rw [hm, hn] at e1
      linear_combination e1
  have s : m + n ≠ 0 := by
    intro g
    apply hX
    have : n = -m := by linear_combination g
    subst this
    linear_combination hm - k
  have hp : ∀ {t Z : K'}, Z ≠ 0 → Z = t ^ 2 - 1 → t + 1 ≠ 0 ∧ t - 1 ≠ 0 := by
    intro t Z hZ g
    refine ⟨fun c => hZ ?_, fun c => hZ ?_⟩
    · linear_combination g + (t - 1) * c
    · linear_combination g + (t + 1) * c
  obtain ⟨m1, m2⟩ := hp hX hm
  obtain ⟨n1, n2⟩ := hp hX' hn
  refine ⟨?_, ?_⟩
  · rw [show X' * (m * X) + X * (n * X') = (m + n) * X * X' by ring]
    exact mul_ne_zero (mul_ne_zero s hX) hX'
  · obtain ⟨r, hr⟩ : ∃ r, r * (m + n) = m * n + 1 := ⟨(m * n + 1) / (m + n), by field_simp⟩
    have hL : L = m + n - r := by
      apply mul_right_cancel₀ s
      linear_combination k + hr
    have h3 : L ^ 2 - 1 - X - X' = r ^ 2 - 1 := by
      rw [hL, hm, hn]; linear_combination (-2) * hr
    have h4 : -(L * (r ^ 2 - 1 - X) + m * X) = r * (r ^ 2 - 1) := by
      rw [hL, hm]; linear_combination (-m - r) * hr
    have r1 : (r + 1) * (m + n) = (m + 1) * (n + 1) := by linear_combination hr
    have r2 : (r - 1) * (m + n) = (m - 1) * (n - 1) := by linear_combination hr
    have r3 : r + 1 ≠ 0 := fun c => mul_ne_zero m1 n1 (by rw [← r1, c, zero_mul])
    have r4 : r - 1 ≠ 0 := fun c => mul_ne_zero m2 n2 (by rw [← r2, c, zero_mul])
    have r5 : r ^ 2 - 1 ≠ 0 := by
      rw [show r ^ 2 - 1 = (r + 1) * (r - 1) by ring]; exact mul_ne_zero r3 r4
    rw [h3, h4, fr_eq r5, fr_eq hX, fr_eq hX', div_mul_div_comm, ← r1, ← r2, mul_div_mul_right _ _ s]

theorem mlt {a b M : Γ} (ha : a < 1) (hb : b ≤ M) (hM : 0 < M) : a * b < M := by
  calc a * b ≤ a * M := by gcongr
    _ < 1 * M := by gcongr
    _ = M := one_mul M

theorem far {x y a b c : K} (e : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (h6 : v c < 1) (h0 : c ≠ 0)
    (h2 : v a ≤ 1) (h4 : v b ≤ v c) : ¬ (v x ≤ v c ∧ v y ≤ v c) := by
  rintro ⟨hx, hy⟩
  have p : 0 < v c := by simpa [pos_iff_ne_zero] using h0
  have hx1 := hx.trans_lt h6
  have hy1 := hy.trans_lt h6
  have e' : c = y * y - (x * x) * x - x * (a * x) - x * b := by linear_combination -e
  have : v (y * y - (x * x) * x - x * (a * x) - x * b) < v c := by
    refine v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
      refine mlt ?_ ?_ p <;> try assumption
    · rw [map_mul]; exact mlt hx1 hx1.le zero_lt_one
    · rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hx
  rw [← e'] at this
  exact lt_irrefl _ this

theorem near {x y x' y' a b m : K} {M : Γ} (t : v 2 = 1) (e1 : m * (x - x') = y - y')
    (e2 : m * (y + y') = x ^ 2 + x * x' + x' ^ 2 + a * (x + x') + b) (hx : v x ≤ M) (hy : v y ≤ M)
    (hx' : v x' ≤ M) (hy' : v y' ≤ M) (hM : M < 1) (ha : v (a - 1) < 1) (hb : v b < M)
    (hm : v (m - 1) < 1) : v (y - x) < M ∧ v (y' - x') < M := by
  have p : 0 < M := zero_le.trans_lt hb
  have k1 : v ((m - 1) * (x - x')) < M := by
    rw [map_mul]; exact mlt hm (v.map_sub_le hx hx') p
  have k2 : v (x * x + x * x' + x' * x' + (a - 1) * (x + x') + b - (m - 1) * (y + y')) < M := by
    refine v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) hb) ?_ <;>
      rw [map_mul]
    · exact mlt (hx.trans_lt hM) hx p
    · exact mlt (hx.trans_lt hM) hx' p
    · exact mlt (hx'.trans_lt hM) hx' p
    · exact mlt ha (v.map_add_le hx hx') p
    · exact mlt hm (v.map_add_le hy hy') p
  have a1 := v.map_add_lt k2 k1
  have a2 := v.map_sub_lt k2 k1
  rw [show x * x + x * x' + x' * x' + (a - 1) * (x + x') + b - (m - 1) * (y + y') + (m - 1) * (x - x')
    = 2 * (y - x) by linear_combination e1 - e2, map_mul, t, one_mul] at a1
  rw [show x * x + x * x' + x' * x' + (a - 1) * (x + x') + b - (m - 1) * (y + y') - (m - 1) * (x - x')
    = 2 * (y' - x') by linear_combination -e1 - e2, map_mul, t, one_mul] at a2
  exact ⟨a1, a2⟩

theorem both {x y : K} (t : v 2 = 1) (h1 : v (y - x) < max (v x) (v y))
    (h2 : v (-y - x) < max (v x) (v y)) : False := by
  have a1 := v.map_add_lt h1 h2
  have a2 := v.map_sub_lt h1 h2
  rw [show y - x + (-y - x) = -(2 * x) by ring, v.map_neg, map_mul, t, one_mul] at a1
  rw [show y - x - (-y - x) = 2 * y by ring, map_mul, t, one_mul] at a2
  exact lt_irrefl _ (max_lt a1 a2)
end MoretBaillyTheory.NodalReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule EllipticTateModule.PointReductionHomomorphism
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.NodalReduction
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {W : WeierstrassCurve K}

structure NodalReductionHypotheses (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K) : Prop where
  rd : IsResidueEmbedding v π
  h1 : W.a₁ = 0
  h3 : W.a₃ = 0
  h6 : v W.a₆ < 1
  h0 : W.a₆ ≠ 0
  h2 : v (W.a₂ - 1) ≤ v W.a₆
  h4 : v W.a₄ ≤ v W.a₆

theorem NodalReductionHypotheses.co (H : NodalReductionHypotheses v π W) : Rl v π W.a₂ 1 ∧ Rl v π W.a₄ 0 ∧ Rl v π W.a₆ 0 := by
  have z : ∀ a, v a ≤ v W.a₆ → Rl v π a 0 := fun a ha =>
    ⟨(ha.trans_lt H.h6).le, (H.rd.ker a (ha.trans_lt H.h6).le).2 (ha.trans_lt H.h6)⟩
  refine ⟨?_, z _ H.h4, z _ le_rfl⟩
  simpa using Rl.add H.rd (z _ H.h2) (Rl.one H.rd)

theorem NodalReductionHypotheses.eq (H : NodalReductionHypotheses v π W) {x y : K} (h : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    π y ^ 2 = π x ^ 3 + π x ^ 2 := by
  obtain ⟨a2, a4, a6⟩ := H.co
  have hr := H.rd
  have X : Rl v π x (π x) := ⟨hx, rfl⟩
  have Y : Rl v π y (π y) := ⟨hy, rfl⟩
  have : π y ^ 2 = π x ^ 3 + 1 * π x ^ 2 + 0 * π x + 0 := by
    refine Rl.eq (v := v) (π := π) ?_ ?_ (eqn H.h1 H.h3 h) <;>
    repeat' first | assumption | apply Rl.add hr | apply Rl.mul hr | apply Rl.pow hr
  linear_combination this

theorem NodalReductionHypotheses.ylt (H : NodalReductionHypotheses v π W) {x y : K} (h : W.toAffine.Nonsingular x y) (hx : v x < 1) (hy : v y ≤ 1) :
    v y < 1 := by
  have e := H.eq h hx.le hy
  rw [(H.rd.ker x hx.le).2 hx] at e
  exact (H.rd.ker y hy).1 (by simpa using e)

theorem NodalReductionHypotheses.add (H : NodalReductionHypotheses v π W) {x y x' y' : K} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x' y') (hx : v x ≤ 1) (hy : v y ≤ 1) (hx' : v x' ≤ 1) (hy' : v y' ≤ 1)
    (nx : π x ≠ 0) (nx' : π x' ≠ 0) (hne : (Point.some x y h : Pt W) + Point.some x' y' h' ≠ 0)
    (hs : v (xc ((Point.some x y h : Pt W) + Point.some x' y' h')) ≤ 1) :
    π x' * π y + π x * π y' ≠ 0 ∧
      fr (π (xc ((Point.some x y h : Pt W) + Point.some x' y' h')))
        (π (yc ((Point.some x y h : Pt W) + Point.some x' y' h'))) = fr (π x) (π y) * fr (π x') (π y') := by
  obtain ⟨m, e1, e2, e3, e4⟩ := sum H.h1 H.h3 h h' hne
  obtain ⟨a2, a4, a6⟩ := H.co
  have hr := H.rd
  rw [e3] at hs
  have hm : v m ≤ 1 := by
    have := v.map_add_le (v.map_add_le (v.map_add_le hs a2.1) hx) hx'
    rw [show m ^ 2 - W.a₂ - x - x' + W.a₂ + x + x' = m ^ 2 by ring, map_pow] at this
    exact (pow_le_one_iff (by norm_num)).1 this
  have X : Rl v π x (π x) := ⟨hx, rfl⟩
  have Y : Rl v π y (π y) := ⟨hy, rfl⟩
  have X' : Rl v π x' (π x') := ⟨hx', rfl⟩
  have Y' : Rl v π y' (π y') := ⟨hy', rfl⟩
  have M : Rl v π m (π m) := ⟨hm, rfl⟩
  have r3 : Rl v π (m ^ 2 - W.a₂ - x - x') (π m ^ 2 - 1 - π x - π x') := by
    repeat' first | assumption | apply Rl.sub hr | apply Rl.pow hr
  have r4 : Rl v π (-(m * (m ^ 2 - W.a₂ - x - x' - x) + y))
      (-(π m * (π m ^ 2 - 1 - π x - π x' - π x) + π y)) :=
    Rl.neg hr (Rl.add hr (Rl.mul hr M (Rl.sub hr r3 X)) Y)
  rw [e3, e4, r3.2, r4.2]
  refine nodal nx nx' (H.eq h hx hy) (H.eq h' hx' hy') ?_ ?_
  · exact Rl.eq (Rl.mul hr M (Rl.sub hr X X')) (Rl.sub hr Y Y') e1
  · refine Rl.eq (v := v) (π := π) (Rl.mul hr M (Rl.add hr Y Y')) ?_ e2
    repeat' first | assumption | apply Rl.add hr | apply Rl.mul hr | apply Rl.pow hr

theorem neg_eq (H : NodalReductionHypotheses v π W) {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h : Pt W) = Point.some x (-y) h' := by
  have e : W.toAffine.negY x y = -y := by simp [negY, toAffine, H.h1, H.h3]
  refine ⟨e ▸ (nonsingular_neg ..).2 h, ?_⟩
  rw [Point.neg_some]
  exact point_some_congr₂ rfl e

theorem pointMap_some₃ (h : K ≃+* K) (hW : W.map (h : K →+* K) = W) (hD : W.Δ ≠ 0) {x y : K}
    (g : W.toAffine.Nonsingular x y) :
    ∃ g', pm W W h (Point.some x y g) = Point.some (h x) (h y) g' := by
  have : W.toAffine.Nonsingular (h x) (h y) := by
    rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hD]
    have := g.1.map (h : K →+* K)
    change (W.map (h : K →+* K)).toAffine.Equation (h x) (h y) at this
    rwa [hW] at this
  exact ⟨this, dif_pos this⟩

theorem first (H : NodalReductionHypotheses v π W) (hD : W.Δ ≠ 0) (t : v 2 = 1) (T : Pt W → Prop)
    (hT : ∀ P, T P → v (xc P) ≤ 1 ∧ v (yc P) ≤ 1) (h : K ≃+* K) (hW : W.map (h : K →+* K) = W)
    (hv : ∀ z, v (h z) = v z) (hp : ∀ z, v z ≤ 1 → π (h z) = π z)
    (hs : ∀ P, T P → T (pm W W h P - P)) (P : Pt W) (hP : T P) :
    pm W W h (pm W W h P - P) = pm W W h P - P := by
  have reg : ∀ Q, T Q → ¬ v (xc Q) < 1 → pm W W h Q = Q := by
    intro Q hQ hq
    rcases Q with _ | ⟨x, y, g⟩
    · rfl
    obtain ⟨hx, hy⟩ : v x ≤ 1 ∧ v y ≤ 1 := hT _ hQ
    have nx : π x ≠ 0 := fun c => hq ((H.rd.ker x hx).1 c)
    by_contra c
    have k := (hT _ (hs _ hQ)).1
    have c' := sub_ne_zero.2 c
    obtain ⟨g', e⟩ := pointMap_some₃ h hW hD g
    obtain ⟨g'', e'⟩ := neg_eq H g
    rw [sub_eq_add_neg, e, e'] at k c'
    have := (H.add g' g'' (by rwa [hv]) (by rwa [hv]) hx (by rwa [v.map_neg]) (by rwa [hp _ hx]) nx c' k).1
    apply this
    rw [hp _ hx, hp _ hy, (Rl.neg H.rd ⟨hy, rfl⟩).2]; ring
  by_cases c' : pm W W h P - P = 0
  · rw [c']; rfl
  refine reg _ (hs _ hP) fun k => ?_
  by_cases hq : v (xc P) < 1
  swap
  · exact c' (sub_eq_zero.2 (reg _ hP hq))
  rcases P with _ | ⟨x, y, g⟩
  · exact c' (sub_self (0 : Pt W))
  have hx : v x < 1 := hq
  have hy : v y < 1 := H.ylt g hx (hT _ hP).2
  obtain ⟨g', e⟩ := pointMap_some₃ h hW hD g
  obtain ⟨g'', e'⟩ := neg_eq H g
  rw [sub_eq_add_neg, e, e'] at k c'
  obtain ⟨m, e1, e2, e3, -⟩ := sum H.h1 H.h3 g' g'' c'
  rw [e3] at k
  have ha := H.h2.trans_lt H.h6
  have hf := far (eqn H.h1 H.h3 g) H.h6 H.h0 H.co.1.1 H.h4
  have hb : v W.a₄ < max (v x) (v y) := H.h4.trans_lt (by rwa [← max_le_iff, not_le] at hf)
  have hM := max_lt hx hy
  have l1 := le_max_left (v x) (v y)
  have l2 := le_max_right (v x) (v y)
  have km := v.map_add_lt (v.map_add_lt (v.map_add_lt k ha) ((hv x).trans_lt hx)) hx
  rw [show m ^ 2 - W.a₂ - h x - x + (W.a₂ - 1) + h x + x = (m - 1) * (-(-m - 1)) by ring, map_mul,
    v.map_neg] at km
  by_cases c : v (m - 1) < 1
  · obtain ⟨b1, b2⟩ := near t e1 e2 ((hv x).trans_le l1) ((hv y).trans_le l2) l1
      ((v.map_neg y).trans_le l2) hM ha hb c
    rw [← map_sub, hv] at b1
    exact both t b1 b2
  · have c2 : v (-m - 1) < 1 := by
      by_contra c2
      exact absurd (one_le_mul (not_lt.1 c) (not_lt.1 c2)) (not_le.2 km)
    obtain ⟨b1, b2⟩ := near (x := h x) (y := h (-y)) (x' := x) (y' := y) (m := -m) (a := W.a₂) (b := W.a₄) t
      (by rw [map_neg]; linear_combination -e1) (by rw [map_neg]; linear_combination e2)
      ((hv x).trans_le l1) (((hv _).trans (v.map_neg y)).trans_le l2) l1 l2 hM ha hb c2
    rw [← map_sub, hv] at b1
    exact both t b2 b1

def ph (π : K → K') (P : Pt W) : K' := if P = 0 then 1 else fr (π (xc P)) (π (yc P))

theorem second [CharZero K'] (H : NodalReductionHypotheses v π W) (l : ℕ) (hl : 1 < l)
    (hT : ∀ P : Pt W, l • P = 0 → v (xc P) ≤ 1 ∧ v (yc P) ≤ 1)
    (hR : ∀ P : Pt W, l • P = 0 → P ≠ 0 → π (xc P) ≠ 0) :
    Nat.card {P : Pt W // l • P = 0} ≠ l ^ 2 := by
  have ps : ∀ x y g, ph π (Point.some x y g : Pt W) = fr (π x) (π y) := fun x y g =>
    if_neg (Point.some_ne_zero g)
  have p0 : ph π (0 : Pt W) = 1 := if_pos rfl
  have nz : ∀ x y g, l • (Point.some x y g : Pt W) = 0 → π x ≠ 0 ∧ π y - π x ≠ 0 ∧ π y + π x ≠ 0 := by
    intro x y g hP
    have nx : π x ≠ 0 := hR _ hP (Point.some_ne_zero g)
    have e := H.eq g (hT _ hP).1 (hT _ hP).2
    have : (π y - π x) * (π y + π x) ≠ 0 := by
      rw [show (π y - π x) * (π y + π x) = π x ^ 3 by linear_combination e]
      exact pow_ne_zero _ nx
    exact ⟨nx, mul_ne_zero_iff.1 this⟩
  have ad : ∀ P Q : Pt W, l • P = 0 → l • Q = 0 → ph π (P + Q) = ph π P * ph π Q := by
    intro P Q hP hQ
    have hS : l • (P + Q) = 0 := by rw [smul_add, hP, hQ, add_zero]
    rcases P with _ | ⟨x, y, g⟩
    · rw [← Point.zero_def, zero_add, p0, one_mul]
    rcases Q with _ | ⟨x', y', g'⟩
    · rw [← Point.zero_def, add_zero, p0, mul_one]
    obtain ⟨n1, n2, n3⟩ := nz _ _ _ hP
    by_cases c : (Point.some x y g : Pt W) + Point.some x' y' g' = 0
    · rw [c, p0, ps, ps]
      obtain ⟨g'', e'⟩ := neg_eq H g
      have := (eq_neg_of_add_eq_zero_right c).trans e'
      obtain ⟨rfl, rfl⟩ := Point.some.inj this
      rw [(Rl.neg H.rd ⟨(hT _ hP).2, rfl⟩ : Rl v π (-y) (-π y)).2, fr, fr,
        show -π y - π x' = -(π y + π x') by ring, show -π y + π x' = -(π y - π x') by ring, neg_div_neg_eq]
      field_simp
    · rw [ps, ps, ph, if_neg c]
      exact (H.add g g' (hT _ hP).1 (hT _ hP).2 (hT _ hQ).1 (hT _ hQ).2 n1 (nz _ _ _ hQ).1 c (hT _ hS).1).2
  have pw : ∀ P : Pt W, l • P = 0 → ∀ n : ℕ, ph π (n • P) = ph π P ^ n := by
    intro P hP n
    induction n with
    | zero => rw [zero_smul, p0, pow_zero]
    | succ n ih => rw [succ_nsmul, ad _ _ (by rw [smul_comm, hP, smul_zero]) hP, ih, pow_succ]
  have rt : ∀ P : Pt W, l • P = 0 → ph π P ^ l = 1 := fun P hP => by rw [← pw P hP, hP, p0]
  have ker : ∀ P : Pt W, l • P = 0 → ph π P = 1 → P = 0 := by
    intro P hP e
    rcases P with _ | ⟨x, y, g⟩
    · rfl
    obtain ⟨n1, n2, n3⟩ := nz _ _ _ hP
    rw [ps, fr, div_eq_one_iff_eq n3] at e
    exact absurd (by linear_combination (-1 / 2 : K') * e) n1
  let f : {P : Pt W // l • P = 0} → (Polynomial.nthRoots l (1 : K')).toFinset := fun P =>
    ⟨ph π P.1, by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact rt _ P.2⟩
  have inj : Function.Injective f := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ e
    have e : ph π P = ph π Q := congrArg Subtype.val e
    have hS : l • (P - Q) = 0 := by rw [smul_sub, hP, hQ, sub_zero]
    have k := ad _ _ hS hQ
    have q : ph π Q ≠ 0 := fun c => by
      have := rt _ hQ
      rw [c, zero_pow (by omega)] at this
      exact zero_ne_one this
    rw [sub_add_cancel, e] at k
    exact Subtype.ext (sub_eq_zero.1 (ker _ hS (mul_right_cancel₀ q (k.symm.trans (one_mul _).symm))))
  have c := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := (Polynomial.nthRoots l (1 : K')).toFinset), Fintype.card_coe] at c
  have c2 := c.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l (1 : K')))
  intro e
  rw [e] at c2
  nlinarith
end MoretBaillyTheory.NodalReduction

open MoretBaillyTheory.NodalReduction in
theorem MoretBaillyTheory.nod (pm : EllipticTateModule.T.PointMapAdditive) (ti : MoretBaillyTheory.T.UnitOrderTorsionIntegral) : MoretBaillyTheory.T.NodalInertiaUnipotent := by
  intro K K' _ _ _ Γ _ v π W l rd hD h1 h3 h6 h0 h2 h4 hl _
  have H : NodalReductionHypotheses v π W := ⟨rd, h1, h3, h6, h0, h2, h4⟩
  have un : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1 := fun n hn => by
    have r := Rl.nat rd n
    refine le_antisymm r.1 (not_lt.1 fun g => ?_)
    exact (Nat.cast_ne_zero.2 hn : (n : K') ≠ 0) (r.2 ▸ (rd.ker _ r.1).2 g)
  have hT : ∀ P : Pt W, l • P = 0 → v (xc P) ≤ 1 ∧ v (yc P) ≤ 1 := fun P hP =>
    ti K Γ v W P l hD ⟨by simp [h1], H.co.1.1, by simp [h3], H.co.2.1.1, h6.le⟩ (un l hl.ne_zero) hP
  refine ⟨fun h hW hv hp P hP => ?_, fun hc => ?_⟩
  · refine first H hD (by simpa using un 2 (by norm_num)) (fun P => l • P = 0) hT h hW hv hp ?_ P hP
    intro Q hQ
    have ad := ((pm K K W).1 (h : K →+* K) W hW.symm).2.1
    have e : EllipticTateModule.pm W W h (l • Q) = l • EllipticTateModule.pm W W h Q :=
      map_nsmul (AddMonoidHom.mk' (EllipticTateModule.pm W W (h : K →+* K)) ad) l Q
    rw [smul_sub, ← e, hQ, sub_zero]
    rfl
  · by_contra c
    refine second H l hl.one_lt hT (fun P hP hn k => c ⟨P, hP, ?_⟩) hc
    rcases P with _ | ⟨x, y, g⟩
    · exact absurd rfl hn
    have hx : v x < 1 := (rd.ker x (hT _ hP).1).1 k
    exact ⟨hx, H.ylt g hx (hT _ hP).2, far (eqn h1 h3 g) h6 h0 H.co.1.1 h4⟩

end
end
section
open Polynomial
noncomputable section
namespace MoretBaillyTheory.FunctionFieldPlaceExtension

section
variable {F Fb M : Type} [Field F] [Field Fb] [Algebra F Fb] [Fintype M]

lemma sepOne [Normal F Fb] (act : (Fb ≃ₐ[F] Fb) →* Equiv.Perm M) (N : IntermediateField F Fb)
    [Normal F N] [FiniteDimensional F N] (hN : ∀ σ ∈ N.fixingSubgroup, act σ = 1)
    (d : M → Fb) (hd : d ≠ 0) :
    ∃ c : M → Fb, (∀ σ m, c (act σ m) = σ (c m)) ∧ ∑ m, c m * d m ≠ 0 := by
  classical
  let res : (Fb ≃ₐ[F] Fb) →* (N ≃ₐ[F] N) := AlgEquiv.restrictNormalHom N
  have hcomm : ∀ (σ : Fb ≃ₐ[F] Fb) (y : N), ((res σ y : N) : Fb) = σ (y : Fb) := fun σ y =>
    AlgEquiv.restrictNormal_commutes σ N y
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective Fb
  choose lift hl using hsurj
  have hfac : ∀ σ τ, res σ = res τ → act σ = act τ := by
    intro σ τ h
    have hm : τ⁻¹ * σ ∈ N.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h1 : σ x = τ x := by
        have e1 := hcomm σ ⟨x, hx⟩
        have e2 := hcomm τ ⟨x, hx⟩
        rw [h] at e1
        exact e1.symm.trans e2
      change τ⁻¹ (σ x) = x
      rw [h1]
      exact τ.symm_apply_apply x
    have := hN _ hm
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  obtain ⟨m₀, hm₀⟩ : ∃ m, d m ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd (funext hc)
  letI : Fintype (N ≃ₐ[F] N) := Fintype.ofFinite _
  let mh : (N ≃ₐ[F] N) → (N →* Fb) := fun g => (N.val : N →* Fb).comp (g : N →* N)
  have hinj : Function.Injective mh := by
    intro g g' h
    ext x
    exact congrArg (fun f : N →* Fb => f x) h
  have li : LinearIndependent Fb (fun g : N ≃ₐ[F] N => (mh g : N → Fb)) :=
    (linearIndependent_monoidHom N Fb).comp mh hinj
  obtain ⟨z, hz⟩ : ∃ z : N, ∑ g : N ≃ₐ[F] N, d (act (lift g) m₀) * ((g z : N) : Fb) ≠ 0 := by
    by_contra hc
    push Not at hc
    have := Fintype.linearIndependent_iff.mp li (fun g => d (act (lift g) m₀)) (by
      funext z
      simpa [mh, Finset.sum_apply] using hc z) 1
    have h1 : act (lift 1) = 1 := by
      rw [hfac (lift 1) 1 (by rw [hl, map_one]), map_one]
    rw [h1] at this
    exact hm₀ this
  refine ⟨fun m => ∑ g : N ≃ₐ[F] N, if act (lift g) m₀ = m then ((g z : N) : Fb) else 0, ?_, ?_⟩
  · intro σ m
    have hact : ∀ g, act (lift (res σ * g)) = act σ * act (lift g) := by
      intro g
      rw [← map_mul]
      exact hfac _ _ (by rw [hl, map_mul, hl])
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft (res σ)) _ _ fun g => ?_).symm
    have e : (act (lift (Equiv.mulLeft (res σ) g)) m₀ = act σ m) ↔ act (lift g) m₀ = m := by
      change act (lift (res σ * g)) m₀ = _ ↔ _
      rw [hact, Equiv.Perm.mul_apply]
      exact (act σ).injective.eq_iff
    by_cases h : act (lift g) m₀ = m
    · rw [if_pos h, if_pos (e.mpr h)]
      exact (hcomm σ (g z)).symm
    · rw [if_neg h, if_neg (mt e.mp h), map_zero]
  · have : ∑ m, (∑ g : N ≃ₐ[F] N, if act (lift g) m₀ = m then ((g z : N) : Fb) else 0) * d m
        = ∑ g : N ≃ₐ[F] N, d (act (lift g) m₀) * ((g z : N) : Fb) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [mul_comm]
    rw [this]
    exact hz
end

theorem sepMain : MoretBaillyTheory.T.EquivariantSeparatingFunctions := by
  intro F _ _ Fb _ _ _ M J _ _ act N hN hact δ hδ
  classical
  haveI := Fintype.ofFinite J
  haveI : Normal F Fb := IsAlgClosure.normal F Fb
  let N' : IntermediateField F Fb := IntermediateField.normalClosure F N Fb
  haveI : Normal F N' := inferInstance
  haveI : FiniteDimensional F N' := inferInstance
  have hle : N ≤ N' := IntermediateField.le_normalClosure N
  have hact' : ∀ σ ∈ N'.fixingSubgroup, act σ = 1 := fun σ hσ =>
    hact σ (IntermediateField.fixingSubgroup_antitone hle hσ)
  let E : Submodule F (M → Fb) :=
    { carrier := {c | ∀ σ m, c (act σ m) = σ (c m)}
      add_mem' := by
        intro a b ha hb σ m
        simp [ha σ m, hb σ m]
      zero_mem' := by
        intro σ m
        simp
      smul_mem' := by
        intro r a ha σ m
        simp [ha σ m] }
  let L : J → (E →ₗ[F] Fb) := fun s =>
    { toFun := fun c => ∑ m, c.1 m * δ s m
      map_add' := by
        intro a b
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.smul_sum] }
  have hne : ∀ s, LinearMap.ker (L s) ≠ ⊤ := by
    intro s hs
    obtain ⟨c, hc, h⟩ := sepOne act N' hact' (δ s) (hδ s)
    exact h (LinearMap.mem_ker.mp (hs ▸ Submodule.mem_top : (⟨c, hc⟩ : E) ∈ LinearMap.ker (L s)))
  have key := Subspace.biUnion_ne_univ_of_top_notMem (k := F) (E := E)
    (s := Finset.univ.image fun s => LinearMap.ker (L s)) (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hne)
  obtain ⟨c, hc⟩ : ∃ c : E, c ∉ ⋃ p ∈ Finset.univ.image (fun s => LinearMap.ker (L s)), (p : Set E) := by
    by_contra h
    push Not at h
    exact key (Set.eq_univ_of_forall h)
  refine ⟨c.1, c.2, fun s h => hc ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨LinearMap.ker (L s), Finset.mem_image_of_mem _ (Finset.mem_univ s), LinearMap.mem_ker.mpr h⟩

end MoretBaillyTheory.FunctionFieldPlaceExtension
end
end
section
open Polynomial EllipticTateModule
noncomputable section
namespace MoretBaillyTheory.FunctionFieldPlaceExtension

section
variable {K : Type} [Field K]

abbrev ph (K : Type) [Field K] : K[X] →+* AlgClosureRatFunc K := algebraMap K[X] (AlgClosureRatFunc K)

lemma polynomialEmbedding_eq_comp_algebraMap : ph K = (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).comp (algebraMap K[X] (FractionRing K[X])) :=
  IsScalarTower.algebraMap_eq _ _ _

lemma polynomialEmbedding_injective : Function.Injective (ph K) := by
  rw [polynomialEmbedding_eq_comp_algebraMap]
  exact (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective.comp (IsFractionRing.injective _ _)

lemma rootRange [IsAlgClosed K] {k : Type} [Field k] (ι : K →+* k) (P : K[X]) (hP : P ≠ 0) (x : k)
    (h : P.eval₂ ι x = 0) : x ∈ ι.range := by
  letI := ι.toAlgebra
  have hi : IsIntegral K x := isAlgebraic_iff_isIntegral.mp ⟨P, hP, h⟩
  have := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact this

lemma exPlace (a : K) : ∃ O : ValuationSubring (AlgClosureRatFunc K), (∀ p, ph K p ∈ O) ∧ ph K (X - C a) ∈ O.nonunits := by
  let A := (ph K).range
  let x : A := ⟨ph K (X - C a), ⟨_, rfl⟩⟩
  have hI : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := hu.exists_right_inv
    have h1 : ph K ((X - C a) * q) = ph K 1 := by
      rw [map_mul, map_one]
      exact congrArg Subtype.val hq
    have h2 := congrArg (eval a) (polynomialEmbedding_injective h1)
    simp at h2
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨O, fun p => h1 ⟨p, rfl⟩, h2 ⟨x, Ideal.subset_span rfl, rfl⟩⟩

lemma exists_place_of_valuationSubring [IsAlgClosed K] (a : K) (O : ValuationSubring (AlgClosureRatFunc K)) (hA : ∀ p, ph K p ∈ O)
    (hm : ph K (X - C a) ∈ O.nonunits) : ∃ p : PlaceOverPoint₂ a, p.O = O := by
  classical
  let A' : K[X] →+* O := (ph K).codRestrict O hA
  let ρ : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let ι : K →+* IsLocalRing.ResidueField O := ρ.comp (A'.comp C)
  have hv : (⟨ph K (X - C a), hA _⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    obtain ⟨_, h⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
    exact h
  have key : ∀ p : K[X], ρ (A' p) = ι (p.eval a) := by
    intro p
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := p)
    have h0 : ρ (A' (X - C a)) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hv
    have h1 : ρ (A' (p - C (p.eval a))) = 0 := by
      rw [hq, map_mul, map_mul, h0, zero_mul]
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact h1
  have hcomp : ρ.comp A' = ι.comp (evalRingHom a) := RingHom.ext key
  have hsurj : Function.Surjective ι := by
    intro y
    obtain ⟨zz, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨P, hP, hz⟩ : IsAlgebraic K[X] (zz : AlgClosureRatFunc K) := by
      haveI : Algebra.IsAlgebraic K[X] (AlgClosureRatFunc K) :=
        (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing K[X])).mpr inferInstance
      exact Algebra.IsAlgebraic.isAlgebraic _
    have hxu : ¬ IsUnit (C (X - C a) : K[X][X]) := by
      rw [Polynomial.isUnit_C]
      exact not_isUnit_X_sub_C a
    obtain ⟨n, P', hnd, rfl⟩ := WfDvdMonoid.max_power_factor' hP hxu
    have hz' : aeval (zz : AlgClosureRatFunc K) P' = 0 := by
      rw [map_mul, map_pow, aeval_C] at hz
      refine (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ?_)
      intro h0
      have : (X - C a : K[X]) = 0 := polynomialEmbedding_injective (by rw [map_zero]; exact h0)
      exact X_sub_C_ne_zero a this
    have hPb : P'.map (evalRingHom a) ≠ 0 := by
      intro h0
      refine hnd (C_dvd_iff_dvd_coeff _ _ |>.mpr fun i => ?_)
      have := congrArg (fun r => coeff r i) h0
      simp only [coeff_map, coeff_zero, coe_evalRingHom] at this
      exact dvd_iff_isRoot.mpr this
    have h0 : P'.eval₂ A' zz = 0 := by
      apply Subtype.ext
      have := hom_eval₂ P' A' O.subtype zz
      change O.subtype _ = _
      rw [this]
      exact hz'
    have h1 : (P'.map (evalRingHom a)).eval₂ ι (ρ zz) = 0 := by
      rw [eval₂_map, ← hcomp, ← hom_eval₂, h0, map_zero]
    obtain ⟨w, hw⟩ := rootRange ι _ hPb _ h1
    exact ⟨w, hw⟩
  let e : K ≃+* IsLocalRing.ResidueField O := RingEquiv.ofBijective ι ⟨ι.injective, hsurj⟩
  have he : ∀ c, e.symm (ι c) = c := fun c => e.symm_apply_apply c
  let π : AlgClosureRatFunc K → K := fun z => if h : z ∈ O then e.symm (ρ ⟨z, h⟩) else 0
  have hπ : ∀ z (h : z ∈ O), π z = e.symm (ρ ⟨z, h⟩) := fun z h => dif_pos h
  have hle : ∀ x, O.valuation x ≤ 1 ↔ x ∈ O := fun x => O.valuation_le_one_iff x
  refine ⟨⟨O, π, ⟨?_, ?_, ?_, ?_⟩, fun p => ⟨hA p, ?_⟩⟩, rfl⟩
  · rw [hπ 1 O.one_mem]
    have : (⟨1, O.one_mem⟩ : O) = 1 := rfl
    rw [this, map_one, map_one]
  · intro x y hx hy
    have hx' := (hle x).mp hx
    have hy' := (hle y).mp hy
    rw [hπ _ (O.add_mem x y hx' hy'), hπ _ hx', hπ _ hy', ← map_add, ← map_add]
    rfl
  · intro x y hx hy
    have hx' := (hle x).mp hx
    have hy' := (hle y).mp hy
    rw [hπ _ (O.mul_mem x y hx' hy'), hπ _ hx', hπ _ hy', ← map_mul, ← map_mul]
    rfl
  · intro x hx
    have hx' := (hle x).mp hx
    rw [hπ _ hx', map_eq_zero_iff e.symm e.symm.injective,
      IsLocalRing.residue_eq_zero_iff]
    exact O.valuation_lt_one_iff ⟨x, hx'⟩
  · rw [hπ _ (hA p)]
    exact (congrArg e.symm (key p)).trans (he _)
end

end MoretBaillyTheory.FunctionFieldPlaceExtension
end
end
section
open Polynomial EllipticTateModule
noncomputable section
namespace MoretBaillyTheory.FunctionFieldPlaceExtension

section
variable {K : Type} [Field K]

lemma invMem [IsAlgClosed K] (O : ValuationSubring (AlgClosureRatFunc K)) (hA : ∀ p, ph K p ∈ O)
    (hc : ∀ a : K, ph K (X - C a) ∉ O.nonunits) (n : ℕ) :
    ∀ p : K[X], p ≠ 0 → p.natDegree = n → (ph K p)⁻¹ ∈ O := by
  induction n with
  | zero =>
    intro p hp hn
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero hn⟩
    have hc0 : c ≠ 0 := fun h => hp (by simp [h])
    have : (ph K (C c))⁻¹ = ph K (C c⁻¹) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc0]
      simp
    rw [this]
    exact hA _
  | succ n ih =>
    intro p hp hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      intro h
      have := natDegree_eq_of_degree_eq_some (n := 0) (by simpa using h)
      omega)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hq : q ≠ 0 := fun h => hp (by simp [h])
    have hd : q.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C] at hn
      omega
    rw [map_mul, mul_inv]
    refine O.mul_mem _ _ ?_ (ih q hq hd)
    have h1 : 1 ≤ O.valuation (ph K (X - C r)) := by
      have := hc r
      rwa [ValuationSubring.mem_nonunits_iff, not_lt] at this
    rw [← O.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one h1)).mpr h1

lemma center [IsAlgClosed K] (O : ValuationSubring (AlgClosureRatFunc K)) (hA : ∀ p, ph K p ∈ O) (x : AlgClosureRatFunc K) (hx : x ∉ O) :
    ∃ a : K, ph K (X - C a) ∈ O.nonunits := by
  by_contra hc
  push Not at hc
  have hF : ∀ w : FractionRing K[X], algebraMap (FractionRing K[X]) (AlgClosureRatFunc K) w ∈ O := by
    intro w
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) w
    have e : ∀ p, algebraMap (FractionRing K[X]) (AlgClosureRatFunc K) (algebraMap K[X] _ p) = ph K p := fun p =>
      (RingHom.congr_fun polynomialEmbedding_eq_comp_algebraMap p).symm
    rw [map_div₀, e, e, div_eq_mul_inv]
    exact O.mul_mem _ _ (hA _) (invMem O hA hc _ _ (nonZeroDivisors.ne_zero hv) rfl)
  let f : FractionRing K[X] →+* O := (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).codRestrict O hF
  obtain ⟨p, pm, pe⟩ : IsIntegral (FractionRing K[X]) x := Algebra.IsIntegral.isIntegral x
  have hi : IsIntegral O x := by
    refine ⟨p.map f, pm.map f, ?_⟩
    rw [eval₂_map]
    exact pe
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact hx y.2

lemma integralOf [IsAlgClosed K] (z : AlgClosureRatFunc K) (h : ∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) : IsIntegral K[X] z := by
  have h1 : z ∈ (⨅ V : {V : ValuationSubring (AlgClosureRatFunc K) // Set.range (ph K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hA : ∀ p, ph K p ∈ V := fun p => hV ⟨p, rfl⟩
    by_cases hz : z ∈ V
    · exact hz
    · obtain ⟨a, ha⟩ := center V hA z hz
      obtain ⟨p, rfl⟩ := exists_place_of_valuationSubring a V hA ha
      exact absurd (h a p) hz
  rw [iInf_valuationSubring_superset] at h1
  have h2 : IsIntegral (Subring.closure (Set.range (ph K))) z := h1
  let f : K[X] →+* Subring.closure (Set.range (ph K)) :=
    (ph K).codRestrict _ fun p => Subring.subset_closure ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have : y ∈ (ph K).range := (Subring.closure_le.mpr (fun _ h => h) : _ ≤ (ph K).range) hy
    obtain ⟨p, rfl⟩ := this
    exact ⟨p, rfl⟩
  obtain ⟨P, pm, pe⟩ := h2
  obtain ⟨Q, hQ, -, hm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts (f := f) P).mpr (map_surjective f hf P)) pm
  refine ⟨Q, hm, ?_⟩
  rw [← hQ, eval₂_map] at pe
  exact pe

lemma fixedRange [CharZero K] (z : AlgClosureRatFunc K) (hi : IsIntegral K[X] z)
    (hg : ∀ h, Geo h → h z = z) : z ∈ Set.range (algebraMap K[X] (AlgClosureRatFunc K)) := by
  haveI : CharZero (FractionRing K[X]) := charZero_of_injective_algebraMap
    (R := K) (algebraMap K (FractionRing K[X])).injective
  haveI : IsSepClosure (FractionRing K[X]) (AlgClosureRatFunc K) :=
    IsSepClosure.of_isAlgClosure_of_perfectField _ _
  haveI : IsGalois (FractionRing K[X]) (AlgClosureRatFunc K) := inferInstance
  have hz : z ∈ Set.range (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro f
    refine hg f.toRingEquiv fun p => ?_
    have := f.commutes (algebraMap K[X] (FractionRing K[X]) p)
    rw [RingHom.congr_fun polynomialEmbedding_eq_comp_algebraMap p]
    exact this
  obtain ⟨w, rfl⟩ := hz
  have hw : IsIntegral K[X] w :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (FractionRing K[X]) (AlgClosureRatFunc K))
      (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective).mp hi
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw
  exact ⟨p, RingHom.congr_fun polynomialEmbedding_eq_comp_algebraMap p⟩

lemma extEquiv (θ : K[X] ≃+* K[X]) :
    ∃ g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, ∀ p, g (algebraMap K[X] (AlgClosureRatFunc K) p) = algebraMap K[X] (AlgClosureRatFunc K) (θ p) := by
  let e : FractionRing K[X] ≃+* FractionRing K[X] := IsFractionRing.ringEquivOfRingEquiv θ
  refine ⟨IsAlgClosure.equivOfEquiv (AlgClosureRatFunc K) (AlgClosureRatFunc K) e, fun p => ?_⟩
  rw [RingHom.congr_fun polynomialEmbedding_eq_comp_algebraMap p, RingHom.congr_fun polynomialEmbedding_eq_comp_algebraMap (θ p)]
  simp only [RingHom.comp_apply]
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  exact congrArg _ (IsFractionRing.ringEquivOfRingEquiv_algebraMap θ p)
end

end MoretBaillyTheory.FunctionFieldPlaceExtension
end
end
section
noncomputable section
namespace MoretBaillyTheory

theorem placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality := by
  intro K _ _ _
  refine ⟨fun a => ?_, fun z h => FunctionFieldPlaceExtension.integralOf z h, fun z hi hg => FunctionFieldPlaceExtension.fixedRange z hi hg,
    FunctionFieldPlaceExtension.extEquiv⟩
  obtain ⟨O, hA, hm⟩ := FunctionFieldPlaceExtension.exPlace a
  obtain ⟨p, -⟩ := FunctionFieldPlaceExtension.exists_place_of_valuationSubring a O hA hm
  exact ⟨p⟩

theorem sep : MoretBaillyTheory.T.EquivariantSeparatingFunctions := FunctionFieldPlaceExtension.sepMain

end MoretBaillyTheory

end
end
section
open Polynomial EllipticTateModule
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory
namespace ValuationIntegrality

theorem coeff_mem {L : Type} [Field L] (V : ValuationSubring L) (z : L) (g : L[X])
    (hf : ∀ i, ((X - C z) * g).coeff i ∈ V) (i : ℕ) : g.coeff i ∈ V := by
  have h0 : ((X - C z) * g).coeff 0 = -(z * g.coeff 0) := by simp [sub_mul]
  have h1 : ∀ i, ((X - C z) * g).coeff (i + 1) = g.coeff i - z * g.coeff (i + 1) := by
    intro i; simp [sub_mul, coeff_X_mul]
  by_cases hz : z ∈ V
  · have : ∀ n i, g.natDegree < i + n → g.coeff i ∈ V := by
      intro n
      induction n with
      | zero => intro i hi; rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi)]; exact V.zero_mem
      | succ n ih =>
        intro i hi
        have e : g.coeff i = ((X - C z) * g).coeff (i + 1) + z * g.coeff (i + 1) := by
          rw [h1]; ring
        rw [e]
        exact V.add_mem _ _ (hf _) (V.mul_mem _ _ hz (ih _ (by omega)))
    exact this (g.natDegree + 1) i (by omega)
  · have hi : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hz
    have z0 : z ≠ 0 := by rintro rfl; exact hz V.zero_mem
    induction i with
    | zero =>
      have e : g.coeff 0 = -(z⁻¹ * ((X - C z) * g).coeff 0) := by rw [h0]; field_simp
      rw [e]; exact V.neg_mem _ (V.mul_mem _ _ hi (hf _))
    | succ i ih =>
      have e : g.coeff (i + 1) = z⁻¹ * (g.coeff i + -((X - C z) * g).coeff (i + 1)) := by
        rw [h1]; field_simp; ring
      rw [e]; exact V.mul_mem _ _ hi (V.add_mem _ _ ih (V.neg_mem _ (hf _)))

theorem lt_iff {L : Type} [Field L] (V : ValuationSubring L) (w : L) :
    V.valuation w < 1 ↔ w = 0 ∨ w⁻¹ ∉ V := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]

variable {K : Type} [Field K] {a : K}

theorem pol_lt (p : PlaceOverPoint₂ a) (q : K[X]) :
    p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) q) < 1 ↔ q.eval a = 0 := by
  rw [← (p.pol q).2, p.rd.ker _ ((p.O.valuation_le_one_iff _).2 (p.pol q).1)]

theorem int_mem (p : PlaceOverPoint₂ a) {x : AlgClosureRatFunc K} (hx : IsIntegral K[X] x) : x ∈ p.O := by
  let φ : K[X] →+* p.O := (algebraMap K[X] (AlgClosureRatFunc K)).codRestrict p.O (fun q => (p.pol q).1)
  have h : IsIntegral p.O x := hx.map_of_comp_eq φ (RingHom.id _) (by ext <;> rfl)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact y.2

theorem inj : Function.Injective (algebraMap K[X] (AlgClosureRatFunc K)) := by
  rw [IsScalarTower.algebraMap_eq K[X] (FractionRing K[X]) (AlgClosureRatFunc K)]
  exact (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective.comp (IsFractionRing.injective _ _)

theorem prim (a : K) (z : AlgClosureRatFunc K) : ∃ f : K[X][X], aeval z f = 0 ∧ ∃ i, (f.coeff i).eval a ≠ 0 := by
  have hz : IsAlgebraic K[X] z :=
    (IsFractionRing.isAlgebraic_iff K[X] (FractionRing K[X]) (AlgClosureRatFunc K)).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨f, f0, hf⟩ := hz
  refine ⟨f.primPart, ?_, ?_⟩
  · rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at hf
    refine (mul_eq_zero.1 hf).resolve_left fun h => f0 ?_
    exact content_eq_zero_iff.1 (inj (h.trans (map_zero _).symm))
  · by_contra h
    push Not at h
    have := f.isPrimitive_primPart (X - C a) ((C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 (h i))
    exact not_isUnit_X_sub_C a this

theorem frac (hI : ∀ z : AlgClosureRatFunc K, (∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral K[X] z) (p : PlaceOverPoint₂ a)
    {z : AlgClosureRatFunc K} (hz : z ∈ p.O) :
    ∃ s, IsIntegral K[X] s ∧ IsIntegral K[X] (z * s) ∧ ¬ p.O.valuation s < 1 := by
  obtain ⟨f, hf, i, hi⟩ := prim a z
  obtain ⟨g, hg⟩ : X - C z ∣ f.map (algebraMap K[X] (AlgClosureRatFunc K)) :=
    dvd_iff_isRoot.2 (by rw [IsRoot, eval_map_algebraMap]; exact hf)
  have hc : ∀ i, ((X - C z) * g).coeff i = algebraMap K[X] (AlgClosureRatFunc K) (f.coeff i) := fun i => by
    rw [← hg, coeff_map]
  have gi : ∀ i, IsIntegral K[X] (g.coeff i) := fun i =>
    hI _ fun b q => coeff_mem q.O z g (fun j => by rw [hc]; exact (q.pol _).1) i
  have h0 : ((X - C z) * g).coeff 0 = -(z * g.coeff 0) := by simp [sub_mul]
  have h1 : ∀ i, ((X - C z) * g).coeff (i + 1) = g.coeff i - z * g.coeff (i + 1) := by
    intro i; simp [sub_mul, coeff_X_mul]
  have zi : ∀ i, IsIntegral K[X] (z * g.coeff i) := by
    intro i
    cases i with
    | zero =>
      have e : z * g.coeff 0 = -algebraMap K[X] (AlgClosureRatFunc K) (f.coeff 0) := by rw [← hc, h0, neg_neg]
      rw [e]; exact isIntegral_algebraMap.neg
    | succ i =>
      have e : z * g.coeff (i + 1) = g.coeff i - algebraMap K[X] (AlgClosureRatFunc K) (f.coeff (i + 1)) := by
        rw [← hc, h1]; ring
      rw [e]; exact (gi i).sub isIntegral_algebraMap
  by_contra h
  have hl : ∀ i, p.O.valuation (g.coeff i) < 1 := fun i => by
    by_contra h'; exact h ⟨_, gi i, zi i, h'⟩
  have hl' : ∀ i, p.O.valuation (z * g.coeff i) < 1 := fun i => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((p.O.valuation_le_one_iff _).2 hz) zero_le (hl i)
  apply hi
  rw [← pol_lt p, ← hc]
  cases i with
  | zero => rw [h0, Valuation.map_neg]; exact hl' 0
  | succ i => rw [h1]; exact Valuation.map_sub_lt _ (hl _) (hl' _)

theorem geo_int {h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K} (hh : Geo h) {x : AlgClosureRatFunc K} (hx : IsIntegral K[X] x) :
    IsIntegral K[X] (h x) :=
  hx.map_of_comp_eq (RingHom.id _) (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) (RingHom.ext fun q => (hh q).symm)

theorem geo_symm {h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K} (hh : Geo h) : Geo h.symm := fun q => by
  rw [RingEquiv.symm_apply_eq, hh q]

theorem transfer (hI : ∀ z : AlgClosureRatFunc K, (∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral K[X] z)
    (p p' : PlaceOverPoint₂ a) {h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K} (hh : Geo h)
    (hv : ∀ r, IsIntegral K[X] r → p'.O.valuation (h r) < 1 → p.O.valuation r < 1)
    {z : AlgClosureRatFunc K} (hz : z ∈ p.O) : h z ∈ p'.O := by
  obtain ⟨s, hs, hzs, hl⟩ := frac hI p hz
  have h1 : ¬ p'.O.valuation (h s) < 1 := fun h' => hl (hv s hs h')
  rw [lt_iff, not_or, not_not] at h1
  have e : h z = h (z * s) * (h s)⁻¹ := by rw [map_mul, mul_inv_cancel_right₀ h1.1]
  rw [e]
  exact p'.O.mul_mem _ _ (int_mem p' (geo_int hh hzs)) h1.2

def cen (p : PlaceOverPoint₂ a) : Ideal (integralClosure K[X] (AlgClosureRatFunc K)) :=
  (IsLocalRing.maximalIdeal p.O).comap
    ((algebraMap (integralClosure K[X] (AlgClosureRatFunc K)) (AlgClosureRatFunc K)).codRestrict p.O fun r => int_mem p r.2)

theorem cen_prime (p : PlaceOverPoint₂ a) : (cen p).IsPrime := Ideal.comap_isPrime _ _

theorem mem_cen (p : PlaceOverPoint₂ a) (r : integralClosure K[X] (AlgClosureRatFunc K)) :
    r ∈ cen p ↔ p.O.valuation (r : AlgClosureRatFunc K) < 1 := by
  rw [cen, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]; rfl

theorem geo_alg (g : AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) : Geo (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) := fun q => by
  rw [IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (AlgClosureRatFunc K)]
  exact g.commutes _

theorem exists_geometric_aut_conj_places [CharZero K] (p p' : PlaceOverPoint₂ a) : ∃ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h ∧
    ∀ r, IsIntegral K[X] r → (p'.O.valuation (h r) < 1 ↔ p.O.valuation r < 1) := by
  let : TopologicalSpace (integralClosure K[X] (AlgClosureRatFunc K)) := ⊥
  have : DiscreteTopology (integralClosure K[X] (AlgClosureRatFunc K)) := ⟨rfl⟩
  have : IsGalois (FractionRing K[X]) (AlgClosureRatFunc K) := IsAlgClosure.isGalois _ _
  have : Algebra.IsInvariant K[X] (integralClosure K[X] (AlgClosureRatFunc K)) (AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) :=
    ⟨fun b hb => by
      have h : (b : AlgClosureRatFunc K) ∈ (⊥ : IntermediateField (FractionRing K[X]) (AlgClosureRatFunc K)) :=
        (InfiniteGalois.mem_bot_iff_fixed _).2 fun f => congrArg Subtype.val (hb f)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h
      have ci : IsIntegral K[X] c :=
        (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective).1 (hc ▸ b.2)
      obtain ⟨q, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ci
      refine ⟨q, Subtype.ext ?_⟩
      rw [← hc, ← IsScalarTower.algebraMap_apply]; rfl⟩
  have : ContinuousSMul (AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) (integralClosure K[X] (AlgClosureRatFunc K)) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
      have h : (MulAction.stabilizer (AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) x :
          Set (AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K)) =
          MulAction.stabilizer (AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) (x : AlgClosureRatFunc K) := by
        ext g
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [h]
      exact stabilizer_isOpen_of_isIntegral _
  have := cen_prime p
  have := cen_prime p'
  have hu : (cen p).under K[X] = (cen p').under K[X] := by
    ext q
    rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, mem_cen, mem_cen]
    exact (pol_lt p q).trans (pol_lt p' q).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := K[X])
    (G := AlgClosureRatFunc K ≃ₐ[FractionRing K[X]] AlgClosureRatFunc K) (cen p) (cen p') hu
  refine ⟨g, geo_alg g, fun r hr => ?_⟩
  have := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := cen p) (x := ⟨r, hr⟩)
  rw [← hg, mem_cen, mem_cen] at this
  exact this

theorem pi_eq (p : PlaceOverPoint₂ a) {z : AlgClosureRatFunc K} (hz : z ∈ p.O) (c : K) :
    p.π z = c ↔ p.O.valuation (z + algebraMap K[X] (AlgClosureRatFunc K) (C (-c))) < 1 := by
  have h1 := (p.O.valuation_le_one_iff _).2 hz
  have h2 := (p.O.valuation_le_one_iff _).2 (p.pol (C (-c))).1
  rw [← p.rd.ker _ (Valuation.map_add_le _ h1 h2), p.rd.add _ _ h1 h2, (p.pol _).2, eval_C,
    add_neg_eq_zero]

theorem conj [CharZero K] (hI : ∀ z : AlgClosureRatFunc K, (∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral K[X] z)
    (p p' : PlaceOverPoint₂ a) : ∃ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h ∧ (∀ z, h z ∈ p'.O ↔ z ∈ p.O) ∧
      ∀ z ∈ p.O, p'.π (h z) = p.π z := by
  obtain ⟨h, hh, hv⟩ := exists_geometric_aut_conj_places p p'
  have hm : ∀ z, h z ∈ p'.O ↔ z ∈ p.O := fun z =>
    ⟨fun hz => by
      simpa using transfer hI p' p (geo_symm hh) (fun r hr h' => by
        simpa using (hv _ (geo_int (geo_symm hh) hr)).2 h') hz,
    fun hz => transfer hI p p' hh (fun r hr => (hv r hr).1) hz⟩
  refine ⟨h, hh, hm, fun z hz => ?_⟩
  have := (pi_eq p hz _).1 rfl
  rw [pi_eq p' ((hm z).2 hz), ← hh, ← map_add, lt_iff, ← map_inv₀, hm, map_eq_zero_iff _ h.injective,
    ← lt_iff]
  exact this

def pull (p : PlaceOverPoint₂ a) (σ : K ≃+* K) (θ : K[X] ≃+* K[X]) (hθ : ∀ q : K[X], (θ q).eval a = σ (q.eval a))
    (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (hg : ∀ q, g (algebraMap K[X] (AlgClosureRatFunc K) q) = algebraMap K[X] (AlgClosureRatFunc K) (θ q)) :
    PlaceOverPoint₂ a where
  O := p.O.comap (g : AlgClosureRatFunc K →+* AlgClosureRatFunc K)
  π z := σ.symm (p.π (g z))
  rd := by
    have hm : ∀ x, (p.O.comap (g : AlgClosureRatFunc K →+* AlgClosureRatFunc K)).valuation x ≤ 1 → p.O.valuation (g x) ≤ 1 :=
      fun x hx => (p.O.valuation_le_one_iff _).2 
        (((p.O.comap (g : AlgClosureRatFunc K →+* AlgClosureRatFunc K)).valuation_le_one_iff x).1 hx :)
    refine ⟨by simp [p.rd.one], fun x y hx hy => ?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · simp only [map_add, p.rd.add _ _ (hm x hx) (hm y hy)]
    · simp only [map_mul, p.rd.mul _ _ (hm x hx) (hm y hy)]
    · simp only [map_eq_zero_iff _ σ.symm.injective]
      rw [p.rd.ker _ (hm x hx), lt_iff, lt_iff, map_eq_zero_iff _ g.injective, ← map_inv₀]
      rfl
  pol q := by
    refine ⟨?_, ?_⟩
    · change g _ ∈ p.O
      rw [hg]; exact (p.pol _).1
    · simp only [hg, (p.pol _).2, hθ, RingEquiv.symm_apply_apply]

end ValuationIntegrality

theorem dec (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) : MoretBaillyTheory.T.DecompositionGroupsLarge := by
  intro K _ _ _ a p σ θ hθ
  obtain ⟨-, hI, -, hl⟩ := placeExtension_holds K
  obtain ⟨g, hg⟩ := hl θ
  obtain ⟨h, hh, hm, hp⟩ := ValuationIntegrality.conj hI p (ValuationIntegrality.pull p σ θ hθ g hg)
  refine ⟨h.trans g, fun q => ?_, hm, fun z hz => ?_⟩
  · rw [RingEquiv.trans_apply, hh q, hg]
  · rw [← hp z hz]
    exact (σ.apply_symm_apply _).symm

end MoretBaillyTheory
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
def AuxiliaryCurveExistsWithLocalCurves : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
  [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v)
  (D : S → Set (Fb ≃ₐ[F] Fb)), ¬ IsSquare (-1 : F) → DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x) →
  (∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x)) →
  (∀ v x, (∀ σ ∈ D v, σ x = x) → j v x ∈ Set.range (algebraMap (k v) (Ω v))) →
  ∀ (E : WeierstrassCurve F) (E₁ : S → WeierstrassCurve F), E.a₁ = 0 → E.a₃ = 0 → E.Δ ≠ 0 →
  (∀ v, (E₁ v).a₁ = 0 ∧ (E₁ v).a₃ = 0 ∧ (E₁ v).Δ ≠ 0) →
  ∀ (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))), Lev F Fb l ρ →
  ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (E.map (algebraMap F Fb)), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
  (∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) → ∀ S₀ : Set S,
  (∀ v ∈ S₀, ∀ i, ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ (β i) g σ (ρ i σ).val) →
  (∀ v ∉ S₀, ∀ i (β₁ : (Fin 2 → ZMod (l i)) →+ Pt ((E₁ v).map (algebraMap F Fb))), IsTorsionBasis₂ _ _ β₁ →
    ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ β₁ g σ (ρ i σ).val) →
  ∀ U : ∀ v, Set (k v × k v × k v), (∀ v, IsOpen (U v)) →
  (∀ v ∈ S₀, (algebraMap F _ E.a₂, algebraMap F _ E.a₄, algebraMap F _ E.a₆) ∈ U v) →
  (∀ v ∉ S₀, (algebraMap F _ (E₁ v).a₂, algebraMap F _ (E₁ v).a₄, algebraMap F _ (E₁ v).a₆) ∈ U v) →
  ∃ (N : IntermediateField F Fb) (A : WeierstrassCurve Fb), FiniteDimensional F N ∧ Normal F N ∧
    (∀ v, ∀ x ∈ N, j v x ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    A.a₁ = 0 ∧ A.a₃ = 0 ∧ A.Δ ≠ 0 ∧ A.a₂ ∈ N ∧ A.a₄ ∈ N ∧ A.a₆ ∈ N ∧
    (∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt A, IsTorsionBasis₂ A _ α ∧ ∀ σ ∈ N.fixingSubgroup, Eqv A α 1 σ (ρ i σ).val) ∧
    ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ p ∈ U v, j v (σ A.a₂) = algebraMap _ _ p.1 ∧ j v (σ A.a₄) = algebraMap _ _ p.2.1 ∧
      j v (σ A.a₆) = algebraMap _ _ p.2.2

namespace T
def WeierstrassFamilyExists : Prop := ∀ (F : Type) [Field F] [CharZero F] (S : Type) [Finite S] (E : WeierstrassCurve F)
  (E₁ : S → WeierstrassCurve F), E.a₁ = 0 → E.a₃ = 0 → (∀ v, (E₁ v).a₁ = 0 ∧ (E₁ v).a₃ = 0) →
  ∃ (W : WeierstrassCurve F[X]) (τ : S → F), Fam W ∧ W.map (evalRingHom 2) = E ∧ ∀ v, W.map (evalRingHom (τ v)) = E₁ v
def TwistedPlaneModelStrong : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (W : WeierstrassCurve F[X]), ¬ IsSquare (-1 : F) → Fam W → (spc Fb W 2).Δ ≠ 0 →
  ∀ (S : Type) [Finite S] (τ : S → F), (∀ v, (spc Fb W (algebraMap F Fb (τ v))).Δ ≠ 0) →
  ∀ (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))), Lev F Fb l ρ →
  ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 2), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
  (∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) →
  ∃ Φ Ψ : F[X][Y], Φ.Monic ∧ Irreducible (Φ.map (mapRingHom (algebraMap F Fb))) ∧ Φ ∣ Ψ ∧
    (∀ a b : Fb, (spc Fb W a).Δ ≠ 0 → ev2 Φ a b = 0 → ev2 (derivative Ψ) a b ≠ 0 →
      ∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W a), IsTorsionBasis₂ _ _ α ∧
        ∀ σ : Fb ≃ₐ[F] Fb, σ a = a → σ b = b → Eqv _ α 1 σ (ρ i σ).val) ∧
    (∀ g : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (g i).det = 1) → ∃ b : Fb, ev2 Φ 2 b = 0 ∧
      ev2 (derivative Ψ) 2 b ≠ 0 ∧ ∀ σ : Fb ≃ₐ[F] Fb, (∀ i, Eqv _ (β i) (g i) σ (ρ i σ).val) → σ b = b) ∧
    ∀ v, ∃ β₁ : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W (algebraMap F Fb (τ v))), (∀ i, IsTorsionBasis₂ _ _ (β₁ i)) ∧
      ∀ g : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (g i).det = 1) → ∃ b : Fb, ev2 Φ (algebraMap F Fb (τ v)) b = 0 ∧
      ev2 (derivative Ψ) (algebraMap F Fb (τ v)) b ≠ 0 ∧ ∀ σ : Fb ≃ₐ[F] Fb, (∀ i, Eqv _ (β₁ i) (g i) σ (ρ i σ).val) → σ b = b
end T
end MoretBaillyTheory
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurveLemmas

theorem core (grp : T.TwoTransvections) (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) {A : Type} [AddCommGroup A]
    (α : (Fin 2 → ZMod l) →+ A) (hα : Function.Injective α)
    (mat : ∀ f : A →+ A, Function.Injective f → ∃ g : GL (Fin 2) (ZMod l), ∀ m, f (α m) = α (g.val *ᵥ m))
    (S : Set (A →+ A)) (h1 : ∃ φ ∈ S, ∀ P, φ P = P)
    (hm : ∀ φ ∈ S, ∀ ψ ∈ S, ∃ χ ∈ S, ∀ P, χ P = φ (ψ P)) (hi : ∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, ψ (φ P) = P)
    (φ : A →+ A) (hφ : φ ∈ S) (hne : ∃ m, φ (α m) ≠ α m) (hun : ∀ m, φ (φ (α m) - α m) = φ (α m) - α m)
    (f₁ f₂ : A →+ A) (i₁ : Function.Injective f₁) (i₂ : Function.Injective f₂)
    (n₁ : ∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, f₁ (φ P) = ψ (f₁ P)) (n₂ : ∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, f₂ (φ P) = ψ (f₂ P))
    (anti : ∀ m, f₁ (f₂ (α m)) + f₂ (f₁ (α m)) = 0)
    (g : Matrix (Fin 2) (Fin 2) (ZMod l)) (hg : g.det = 1) : ∃ φ ∈ S, ∀ m, α (g *ᵥ m) = φ (α m) := by
  let N : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := {M | ∃ φ ∈ S, ∀ m, α (M.val *ᵥ m) = φ (α m)}
      one_mem' := by
        obtain ⟨φ, h, e⟩ := h1
        exact ⟨φ, h, fun m => by simp [e]⟩
      mul_mem' := by
        rintro a b ⟨φ, h, e⟩ ⟨ψ, h', e'⟩
        obtain ⟨χ, hc, ec⟩ := hm φ h ψ h'
        exact ⟨χ, hc, fun m => by rw [ec, ← e', ← e, Units.val_mul, mulVec_mulVec]⟩
      inv_mem' := by
        rintro a ⟨φ, h, e⟩
        obtain ⟨ψ, h', e'⟩ := hi φ h
        refine ⟨ψ, h', fun m => ?_⟩
        rw [← e' (α _), ← e, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] }
  have inj : Function.Injective φ := by
    obtain ⟨ψ, -, e⟩ := hi φ hφ
    exact Function.LeftInverse.injective e
  obtain ⟨u, hu⟩ := mat φ inj
  obtain ⟨x₁, hx₁⟩ := mat f₁ i₁
  obtain ⟨x₂, hx₂⟩ := mat f₂ i₂
  have nrm : ∀ (f : A →+ A) (x : GL (Fin 2) (ZMod l)), (∀ m, f (α m) = α (x.val *ᵥ m)) →
      (∀ φ ∈ S, ∃ ψ ∈ S, ∀ P, f (φ P) = ψ (f P)) → ∀ n ∈ N, x * n * x⁻¹ ∈ N := by
    rintro f x hx hn n ⟨φ, h, e⟩
    obtain ⟨ψ, h', e'⟩ := hn φ h
    refine ⟨ψ, h', fun m => ?_⟩
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← hx, e, e', hx, mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have key := grp l N u {x₁, x₂} ⟨φ, hφ, fun m => (hu m).symm⟩ ?_ ?_ ?_ ?_
    (Matrix.GeneralLinearGroup.mkOfDetNeZero g (by rw [hg]; exact one_ne_zero)) hg
  · exact key
  · rintro rfl
    obtain ⟨m, h⟩ := hne
    exact h (by simpa using hu m)
  · apply Matrix.mulVec_injective
    funext m
    have := hun m
    rw [hu, ← map_sub, hu] at this
    have := hα this
    show _ *ᵥ m = (0 : Matrix (Fin 2) (Fin 2) (ZMod l)) *ᵥ m
    rw [← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this, sub_self, zero_mulVec]
  · rintro x (rfl | rfl)
    · exact nrm f₁ _ hx₁ n₁
    · exact nrm f₂ _ hx₂ n₂
  · intro w hw
    by_contra hc
    push Not at hc
    obtain ⟨c₁, e₁⟩ := hc x₁ (by simp)
    obtain ⟨c₂, e₂⟩ := hc x₂ (by simp)
    have nz : ∀ (x : GL (Fin 2) (ZMod l)) (c : ZMod l), x.val *ᵥ w = c • w → c ≠ 0 := by
      rintro x c e rfl
      apply hw
      have : (x⁻¹).val *ᵥ (x.val *ᵥ w) = 0 := by rw [e, zero_smul, mulVec_zero]
      rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
    have := anti w
    rw [hx₂, hx₁, hx₁, hx₂, ← map_add, ← map_zero α] at this
    have := hα this
    rw [e₁, e₂, mulVec_smul, mulVec_smul, e₁, e₂, smul_smul, smul_smul, ← add_smul] at this
    have h2 : (2 : ZMod l) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    rcases smul_eq_zero.1 this with h | h
    · exact mul_ne_zero h2 (mul_ne_zero (nz _ _ e₁) (nz _ _ e₂)) (by rw [← h]; ring)
    · exact hw h

theorem iter {A : Type} [AddCommGroup A] (φ : A →+ A) (Q : A) (h : φ (φ Q - Q) = φ Q - Q) (n : ℕ) :
    φ^[n] Q = Q + n • (φ Q - Q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, h, succ_nsmul]; abel

theorem cop {A : Type} [AddCommGroup A] {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (ne : l ≠ l') (D : A)
    (h : l • D = 0) (h' : l' • D = 0) : D = 0 := by
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h) (addOrderOf_dvd_of_nsmul_eq_zero h')
  rw [(Nat.coprime_primes hl hl').2 ne] at this
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 this)

theorem surj {A : Type} [AddCommGroup A] (n : ℕ) [Finite {P : A // n • P = 0}] (f : A →+ A)
    (hf : Function.Injective f) (P : A) (h : n • P = 0) : ∃ Q, n • Q = 0 ∧ f Q = P := by
  let F : {P : A // n • P = 0} → {P : A // n • P = 0} := fun Q => ⟨f Q.1, by rw [← map_nsmul, Q.2, map_zero]⟩
  have : Function.Injective F := fun a b e => Subtype.ext (hf (congrArg Subtype.val e))
  obtain ⟨Q, e⟩ := Finite.surjective_of_injective this ⟨P, h⟩
  exact ⟨Q.1, Q.2, congrArg Subtype.val e⟩

section
variable {K K' : Type} [Field K] [Field K']
theorem point_ext_of_coords {W : WeierstrassCurve K} {P Q : Pt W} (hx : xc P = xc Q) (hy : yc P = yc Q) (h : P = 0 ↔ Q = 0) :
    P = Q := by
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩
  · rfl
  · exact (h.1 rfl).symm
  · exact h.2 rfl
  · simp only [xc, yc] at hx hy
    subst hx hy
    rfl

theorem xc_yc_pm {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (σ : K →+* K') (e : W' = W.map σ) (P : Pt W) :
    xc (pm W W' σ P) = σ (xc P) ∧ yc (pm W W' σ P) = σ (yc P) := by
  subst e
  rcases P with _ | ⟨x, y, hP⟩
  · exact ⟨(map_zero σ).symm, (map_zero σ).symm⟩
  · have : (W.map σ).toAffine.Nonsingular (σ x) (σ y) :=
      (WeierstrassCurve.Affine.map_nonsingular W.toAffine σ.injective x y).2 hP
    simp only [pm, dif_pos this, xc, yc, and_self]

theorem neg_c {W : WeierstrassCurve K} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (P : Pt W) :
    xc (-P) = xc P ∧ yc (-P) = -yc P := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact ⟨rfl, neg_zero.symm⟩
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    simp [xc, yc, WeierstrassCurve.Affine.negY, h1, h3]

def ActsByScaledCoords {W : WeierstrassCurve K} (f : Pt W →+ Pt W) (g : K → K) (a b : K) : Prop :=
  Function.Injective f ∧ ∀ P, xc (f P) = a * g (xc P) ∧ yc (f P) = b * g (yc P)

theorem sc_one (hp : EllipticTateModule.T.PointMapAdditive) {W : WeierstrassCurve K} (g : K ≃+* K) (e : W.map (g : K →+* K) = W) :
    ∃ f : Pt W →+ Pt W, ActsByScaledCoords f g 1 1 ∧ ∀ P, f P = pm W W g P := by
  obtain ⟨a, b, -⟩ := (hp K K W).1 (g : K →+* K) W e.symm
  refine ⟨AddMonoidHom.mk' _ b, ⟨a, fun P => ?_⟩, fun _ => rfl⟩
  simpa using xc_yc_pm (g : K →+* K) e.symm P

theorem sc_u (hp : EllipticTateModule.T.PointMapAdditive) {W : WeierstrassCurve K} (g : K ≃+* K) (u : Kˣ)
    (e : W.map (g : K →+* K) = (⟨u, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • W) :
    ∃ f : Pt W →+ Pt W, ActsByScaledCoords f g (u ^ 2) (u ^ 3) := by
  obtain ⟨a, b, -⟩ := (hp K K W).1 (g : K →+* K) _ rfl
  obtain ⟨ε, hε, -⟩ := (hp K K W).2 _ _ e
  refine ⟨ε.toAddMonoidHom.comp (AddMonoidHom.mk' _ b), ε.injective.comp a, fun P => ?_⟩
  have h := xc_yc_pm (g : K →+* K) rfl P
  have h' : ∀ Q, xc (ε Q) = u ^ 2 * xc Q ∧ yc (ε Q) = u ^ 3 * yc Q := by
    rintro (_ | ⟨x, y, hQ⟩)
    · have : ε .zero = .zero := map_zero ε
      rw [this]; simp [xc, yc]
    · obtain ⟨h', e'⟩ := hε x y hQ
      rw [e']; simp [xc, yc]
  have := h' (pm W _ (g : K →+* K) P)
  rw [h.1, h.2] at this
  exact this

theorem ActsByScaledCoords.ext {W : WeierstrassCurve K} {f₁ f₂ f₃ f₄ : Pt W →+ Pt W} (i₁ : Function.Injective f₁)
    (i₂ : Function.Injective f₂) (i₃ : Function.Injective f₃) (i₄ : Function.Injective f₄) (P : Pt W)
    (hx : xc (f₁ (f₂ P)) = xc (f₃ (f₄ P))) (hy : yc (f₁ (f₂ P)) = yc (f₃ (f₄ P))) : f₁ (f₂ P) = f₃ (f₄ P) :=
  point_ext_of_coords hx hy (by rw [map_eq_zero_iff _ i₁, map_eq_zero_iff _ i₂, map_eq_zero_iff _ i₃, map_eq_zero_iff _ i₄])
end
end MoretBaillyTheory.TwistedCurveLemmas
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurveLemmas
variable {K : Type} [Field K]

theorem ActsByScaledCoords.uniq {L : Type} [Field L] {W : WeierstrassCurve L} {f f' : Pt W →+ Pt W} {g : L → L} {a b : L}
    (h : ActsByScaledCoords f g a b) (h' : ActsByScaledCoords f' g a b) (P : Pt W) : f P = f' P :=
  point_ext_of_coords ((h.2 P).1.trans (h'.2 P).1.symm) ((h.2 P).2.trans (h'.2 P).2.symm)
    (by rw [map_eq_zero_iff _ h.1, map_eq_zero_iff _ h'.1])

def S0 (E : WeierstrassCurve (AlgClosureRatFunc K)) : Set (Pt E →+ Pt E) := {φ | ∃ h, Geo h ∧ ActsByScaledCoords φ h 1 1}
def TorsionFixingEndomorphisms (E : WeierstrassCurve (AlgClosureRatFunc K)) (n : ℕ) : Set (Pt E →+ Pt E) := {φ | φ ∈ S0 E ∧ ∀ P, n • P = 0 → φ P = P}

variable {E : WeierstrassCurve (AlgClosureRatFunc K)}
theorem s0_id : AddMonoidHom.id _ ∈ S0 E :=
  ⟨RingEquiv.refl _, fun _ => rfl, fun _ _ h => h, fun P => by simp⟩

theorem s0_comp {φ ψ : Pt E →+ Pt E} (a : φ ∈ S0 E) (b : ψ ∈ S0 E) : φ.comp ψ ∈ S0 E := by
  obtain ⟨h, g, s⟩ := a
  obtain ⟨h', g', s'⟩ := b
  refine ⟨h'.trans h, fun p => by rw [RingEquiv.trans_apply, g', g], s.1.comp s'.1, fun P => ?_⟩
  simp [s.2, s'.2]

theorem s0_iter {φ : Pt E →+ Pt E} (a : φ ∈ S0 E) (n : ℕ) : ∃ ψ ∈ S0 E, ∀ P, ψ P = φ^[n] P := by
  induction n with
  | zero => exact ⟨_, s0_id, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨ψ, h, e⟩ := ih
    exact ⟨_, s0_comp a h, fun P => by rw [Function.iterate_succ_apply', ← e]; rfl⟩

theorem torsionFixing_exists_one (n : ℕ) : ∃ φ ∈ TorsionFixingEndomorphisms E n, ∀ P, φ P = P := ⟨_, ⟨s0_id, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem torsionFixing_exists_mul (n : ℕ) : ∀ φ ∈ TorsionFixingEndomorphisms E n, ∀ ψ ∈ TorsionFixingEndomorphisms E n, ∃ χ ∈ TorsionFixingEndomorphisms E n, ∀ P, χ P = φ (ψ P) :=
  fun φ a ψ b => ⟨_, ⟨s0_comp a.1 b.1, fun P h => by
    rw [AddMonoidHom.comp_apply, b.2 P h, a.2 P h]⟩, fun _ => rfl⟩

theorem torsionFixing_exists_inv (hp : EllipticTateModule.T.PointMapAdditive) (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (n : ℕ) :
    ∀ φ ∈ TorsionFixingEndomorphisms E n, ∃ ψ ∈ TorsionFixingEndomorphisms E n, ∀ P, ψ (φ P) = P := by
  rintro φ ⟨⟨h, g, s⟩, t⟩
  have g' : Geo h.symm := fun p => by rw [RingEquiv.symm_apply_eq, g]
  obtain ⟨ψ, s', -⟩ := sc_one hp h.symm (hE _ g')
  have key : ∀ P, ψ (φ P) = P := fun P =>
    point_ext_of_coords (by simp [s.2, s'.2]) (by simp [s.2, s'.2]) (by rw [map_eq_zero_iff _ s'.1, map_eq_zero_iff _ s.1])
  exact ⟨ψ, ⟨⟨_, g', s'⟩, fun P hP => by conv_lhs => rw [← t P hP]
                                         exact key P⟩, key⟩

theorem exists_mem_ss_intertwining (hp : EllipticTateModule.T.PointMapAdditive) (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (n : ℕ)
    [Finite {P : Pt E // n • P = 0}] (f : Pt E →+ Pt E) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (θ : K[X] ≃+* K[X])
    (hg : ∀ q, g (algebraMap K[X] (AlgClosureRatFunc K) q) = algebraMap K[X] (AlgClosureRatFunc K) (θ q)) (a b : K[X])
    (sf : ActsByScaledCoords f g (algebraMap K[X] (AlgClosureRatFunc K) a) (algebraMap K[X] (AlgClosureRatFunc K) b)) :
    ∀ φ ∈ TorsionFixingEndomorphisms E n, ∃ ψ ∈ TorsionFixingEndomorphisms E n, ∀ P, f (φ P) = ψ (f P) := by
  rintro φ ⟨⟨h, G, s⟩, t⟩
  have g' : Geo ((g.symm.trans h).trans g) := fun p => by
    have : g.symm (algebraMap K[X] (AlgClosureRatFunc K) p) = algebraMap K[X] (AlgClosureRatFunc K) (θ.symm p) := by
      rw [RingEquiv.symm_apply_eq, hg, RingEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, this, G, hg, RingEquiv.apply_symm_apply]
  obtain ⟨ψ, s', -⟩ := sc_one hp _ (hE _ g')
  have key : ∀ P, f (φ P) = ψ (f P) := fun P => ActsByScaledCoords.ext sf.1 s.1 s'.1 sf.1 P
    (by rw [(s'.2 _).1, (sf.2 _).1, (sf.2 _).1, (s.2 _).1, map_mul _ (algebraMap K[X] (AlgClosureRatFunc K) a), g']; simp)
    (by rw [(s'.2 _).2, (sf.2 _).2, (sf.2 _).2, (s.2 _).2, map_mul _ (algebraMap K[X] (AlgClosureRatFunc K) b), g']; simp)
  refine ⟨ψ, ⟨⟨_, g', s'⟩, fun P hP => ?_⟩, key⟩
  obtain ⟨Q, hQ, rfl⟩ := surj n f sf.1 P hP
  rw [← key, t Q hQ]

theorem pi_c {a : K} (p : PlaceOverPoint₂ a) (c : K) (z : AlgClosureRatFunc K) (hz : z ∈ p.O) :
    p.π (algebraMap K[X] (AlgClosureRatFunc K) (C c) * z) = c * p.π z := by
  rw [p.rd.mul _ _ ((p.O.valuation_le_one_iff _).2 (p.pol _).1) ((p.O.valuation_le_one_iff _).2 hz), (p.pol _).2,
    eval_C]

theorem anti {a : K} (p : PlaceOverPoint₂ a) {E' : WeierstrassCurve K} (h1 : E'.a₁ = 0) (h3 : E'.a₃ = 0) (r : Pt E →+ Pt E')
    (n : ℕ) (hr : ∀ P, n • P = 0 → xc P ∈ p.O ∧ yc P ∈ p.O ∧
      xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P) ∧ (r P = 0 → P = 0))
    (σ : K ≃+* K) (b : K) (hb : σ b = -b) (f₁ f₂ : Pt E →+ Pt E) (g₁ g₂ : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K)
    (s₁ : ActsByScaledCoords f₁ g₁ 1 1) (s₂ : ActsByScaledCoords f₂ g₂ (algebraMap K[X] (AlgClosureRatFunc K) (C (-1))) (algebraMap K[X] (AlgClosureRatFunc K) (C b)))
    (p₁ : ∀ z ∈ p.O, p.π (g₁ z) = σ (p.π z)) (o₂ : ∀ z, g₂ z ∈ p.O ↔ z ∈ p.O)
    (p₂ : ∀ z ∈ p.O, p.π (g₂ z) = p.π z) (P : Pt E) (hP : n • P = 0) : f₁ (f₂ P) + f₂ (f₁ P) = 0 := by
  have tor : ∀ (f : Pt E →+ Pt E) Q, n • Q = 0 → n • f Q = 0 := fun f Q h => by rw [← map_nsmul, h, map_zero]
  have c₁ : ∀ Q, n • Q = 0 → xc (r (f₁ Q)) = σ (xc (r Q)) ∧ yc (r (f₁ Q)) = σ (yc (r Q)) := fun Q h => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hr Q h
    obtain ⟨-, -, b3, b4, -⟩ := hr _ (tor f₁ Q h)
    rw [b3, b4, a3, a4, (s₁.2 _).1, (s₁.2 _).2, one_mul, one_mul, p₁ _ a1, p₁ _ a2]
    exact ⟨rfl, rfl⟩
  have c₂ : ∀ Q, n • Q = 0 → xc (r (f₂ Q)) = -1 * xc (r Q) ∧ yc (r (f₂ Q)) = b * yc (r Q) := fun Q h => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hr Q h
    obtain ⟨-, -, b3, b4, -⟩ := hr _ (tor f₂ Q h)
    rw [b3, b4, a3, a4, (s₂.2 _).1, (s₂.2 _).2, pi_c _ _ _ ((o₂ _).2 a1), pi_c _ _ _ ((o₂ _).2 a2), p₂ _ a1, p₂ _ a2]
    exact ⟨rfl, rfl⟩
  have z : ∀ Q, n • Q = 0 → (r Q = 0 ↔ Q = 0) := fun Q h => ⟨(hr Q h).2.2.2.2, fun e => by rw [e, map_zero]⟩
  have t12 := tor f₁ _ (tor f₂ P hP)
  have t21 := tor f₂ _ (tor f₁ P hP)
  apply (z _ (by rw [nsmul_add, t12, t21, add_zero])).1
  rw [map_add, add_eq_zero_iff_eq_neg]
  apply point_ext_of_coords
  · rw [(neg_c h1 h3 _).1, (c₁ _ (tor f₂ P hP)).1, (c₂ _ (tor f₁ P hP)).1, (c₂ P hP).1, (c₁ P hP).1]; simp
  · rw [(neg_c h1 h3 _).2, (c₁ _ (tor f₂ P hP)).2, (c₂ _ (tor f₁ P hP)).2, (c₂ P hP).2, (c₁ P hP).2, map_mul, hb]
    ring
  · rw [neg_eq_zero, z _ t12, z _ t21, map_eq_zero_iff _ s₁.1, map_eq_zero_iff _ s₂.1, map_eq_zero_iff _ s₂.1,
      map_eq_zero_iff _ s₁.1]

theorem alg_inj : Function.Injective (algebraMap K[X] (AlgClosureRatFunc K)) := by
  rw [IsScalarTower.algebraMap_eq K[X] (FractionRing K[X]) (AlgClosureRatFunc K), RingHom.coe_comp]
  exact (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective.comp (IsFractionRing.injective _ _)

theorem v_le {a : K} (p : PlaceOverPoint₂ a) (q : K[X]) (h : q.eval a = 0) :
    p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) q) ≤ p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) (X - C a)) := by
  obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_right' ((p.O.valuation_le_one_iff _).2 (p.pol _).1)

theorem v_eq {a : K} (p : PlaceOverPoint₂ a) (q : K[X]) (h : q.eval a = 0) (h' : (derivative q).eval a ≠ 0) :
    p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) q) = p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) (X - C a)) := by
  obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 h
  have hs : s.eval a ≠ 0 := by simpa using h'
  have l1 := (p.O.valuation_le_one_iff _).2 (p.pol s).1
  have : p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) s) = 1 :=
    le_antisymm l1 (not_lt.1 fun h => hs ((p.pol s).2 ▸ (p.rd.ker _ l1).2 h))
  rw [map_mul, map_mul, this, mul_one]

theorem v_lt {a : K} (p : PlaceOverPoint₂ a) : p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) (X - C a)) < 1 :=
  (p.rd.ker _ ((p.O.valuation_le_one_iff _).2 (p.pol _).1)).1 (by rw [(p.pol _).2]; simp)

theorem unip [CharZero K] [IsAlgClosed K] (hp : EllipticTateModule.T.PointMapAdditive) (nod : T.NodalInertiaUnipotent) (inf : T.InertiaFieldUnramified₂) (p : PlaceOverPoint₂ (1 : K))
    (hE : ∀ h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, Geo h → E.map (h : AlgClosureRatFunc K →+* AlgClosureRatFunc K) = E) (hΔ : E.Δ ≠ 0) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (q₂ q₄ q₆ : K[X]) (e₂ : E.a₂ = algebraMap K[X] (AlgClosureRatFunc K) q₂) (e₄ : E.a₄ = algebraMap K[X] (AlgClosureRatFunc K) q₄)
    (e₆ : E.a₆ = algebraMap K[X] (AlgClosureRatFunc K) q₆) (n₂ : q₂.eval 1 = 1) (n₄ : q₄.eval 1 = 0) (n₆ : q₆.eval 1 = 0)
    (d₆ : (derivative q₆).eval 1 ≠ 0) {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (o : l ≠ 2) (o' : l' ≠ 2)
    (ne : l ≠ l') (hc : Nat.card {P : Pt E // l • P = 0} = l ^ 2) :
    ∃ φ ∈ TorsionFixingEndomorphisms E l', (∃ P, l • P = 0 ∧ φ P ≠ P) ∧ ∀ P, l • P = 0 → φ (φ P - P) = φ P - P := by
  have v6 := v_eq p q₆ n₆ d₆
  have N := fun m (hm : Nat.Prime m) (om : m ≠ 2) => nod (AlgClosureRatFunc K) K _ p.O.valuation p.π E m p.rd hΔ h1 h3
    (by rw [e₆, v6]; exact v_lt p)
    (by rw [e₆, map_ne_zero_iff _ alg_inj]; rintro rfl; simp at d₆)
    (by rw [e₆, v6, e₂, ← map_one (algebraMap K[X] (AlgClosureRatFunc K)), ← map_sub]; exact v_le p _ (by simp [n₂]))
    (by rw [e₆, v6, e₄]; exact v_le p _ n₄) hm om
  obtain ⟨P, hP, vx, vy, hn⟩ := (N l hl o).2 hc
  rw [e₆, v6] at hn
  obtain ⟨I1, I2⟩ := inf K 1 p
  have : ∃ h, Geo h ∧ (∀ z, h z ∈ p.O ↔ z ∈ p.O) ∧ ¬ (h (xc P) = xc P ∧ h (yc P) = yc P) := by
    by_contra hc
    push Not at hc
    exact hn ⟨I2 _ vx fun h a b => (hc h a b).1, I2 _ vy fun h a b => (hc h a b).2⟩
  obtain ⟨h, G, O, mv⟩ := this
  obtain ⟨φ, s, e⟩ := sc_one hp h (hE h G)
  have U : ∀ m, Nat.Prime m → m ≠ 2 → ∀ Q, m • Q = 0 → φ (φ Q - Q) = φ Q - Q := fun m hm om Q hQ => by
    rw [e, e]
    exact (N m hm om).1 h (hE h G) (fun z => (I1 h G O z).1)
      (fun z hz => (I1 h G O z).2 ((p.O.valuation_le_one_iff _).1 hz)) Q hQ
  obtain ⟨ψ, hψ, eψ⟩ := s0_iter (φ := φ) ⟨h, G, s⟩ l'
  have tor : ∀ m : ℕ, ∀ Q, m • Q = 0 → m • (φ Q - Q) = 0 := fun m Q hQ => by
    rw [nsmul_sub, ← map_nsmul, hQ, map_zero, sub_zero]
  refine ⟨ψ, ⟨hψ, fun Q hQ => ?_⟩, ⟨P, hP, fun hh => mv ?_⟩, fun Q hQ => ?_⟩
  · rw [eψ, iter φ Q (U l' hl' o' Q hQ), tor l' Q hQ, add_zero]
  · rw [eψ, iter φ P (U l hl o P hP), add_eq_left] at hh
    have := sub_eq_zero.1 (cop hl hl' ne _ (tor l P hP) hh)
    have c := s.2 P
    rwa [this, one_mul, one_mul, eq_comm, @eq_comm _ (yc P)] at c
  · have u := U l hl o Q hQ
    rw [eψ Q, iter φ Q u, add_sub_cancel_left, map_nsmul, eψ, Function.iterate_fixed u]
end MoretBaillyTheory.TwistedCurveLemmas
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurvePlaneModel
variable {K : Type} [Field K] {V : WeierstrassCurve K}

lemma pt_ext {P Q : Pt V} (h0 : P = 0 ↔ Q = 0) (hx : xc P = xc Q) (hy : yc P = yc Q) : P = Q := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (h0.1 rfl).symm
  rcases Q with _ | ⟨x', y', h'⟩
  · exact h0.2 rfl
  change x = x' at hx
  change y = y' at hy
  subst hx hy
  rfl

def Ok (V : WeierstrassCurve K) (f : K → K) : Prop := ∃ s : K →+* K, ⇑s = f ∧ V = V.map s

lemma exists_injective_addMonoidHom_of_ok (hpm : T.PointMapAdditive) {f : K → K} (h : Ok V f) : ∃ φ : Pt V →+ Pt V, Function.Injective φ ∧
    ∀ P, φ P = pm V V f P ∧ xc (φ P) = f (xc P) ∧ yc (φ P) = f (yc P) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨h1, h2, h3⟩ := (hpm K K V).1 s V hs
  refine ⟨AddMonoidHom.mk' (pm V V s) h2, h1, fun P => ⟨rfl, h3 P, ?_⟩⟩
  change yc (pm V V s P) = _
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero s).symm
  · by_cases hn : V.toAffine.Nonsingular (s x) (s y)
    · simp only [pm, hn, dif_pos]
      rfl
    · exfalso
      have : pm V V s (.some x y h) = pm V V s .zero := by
        simp only [pm, hn, dif_neg, not_false_eq_true]
      exact absurd (h1 this) (by simp)

def Tp (V : WeierstrassCurve K) (l : Fin 2 → ℕ) : Type :=
  {α : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt V // ∀ i, IsTorsionBasis₂ V (l i) (α i)}
abbrev TorsionCoordIndex (l : Fin 2 → ℕ) : Type := Σ i : Fin 2 × Bool, (Fin 2 → ZMod (l i.1))
variable {l : Fin 2 → ℕ}

lemma tors {n : ℕ} (β : (Fin 2 → ZMod n) →+ Pt V) (m : Fin 2 → ZMod n) : n • β m = 0 := by
  rw [← map_nsmul]
  have : n • m = 0 := by
    funext i
    simp
  rw [this, map_zero]

def co (α : Tp V l) (μ : TorsionCoordIndex l) : K := if μ.1.2 then xc (α.1 μ.1.1 μ.2) else yc (α.1 μ.1.1 μ.2)

lemma co_inj {α α' : Tp V l} (h : co α = co α') : α = α' := by
  apply Subtype.ext
  funext i
  refine AddMonoidHom.ext fun m => ?_
  refine pt_ext ?_ (congrFun h ⟨(i, true), m⟩) (congrFun h ⟨(i, false), m⟩)
  rw [map_eq_zero_iff _ (α.2 i).1, map_eq_zero_iff _ (α'.2 i).1]

def act {G : Type} [Group G] (ρ : ∀ i, G →* GL (Fin 2) (ZMod (l i))) : G →* Equiv.Perm (TorsionCoordIndex l) :=
  MonoidHom.toHomPerm
    { toFun := fun σ μ => ⟨μ.1, (ρ μ.1.1 σ).val *ᵥ μ.2⟩
      map_one' := by
        funext μ
        simp
        rfl
      map_mul' := fun σ τ => by
        funext μ
        simp only [map_mul, Units.val_mul, ← mulVec_mulVec]
        rfl }

lemma act_apply {G : Type} [Group G] (ρ : ∀ i, G →* GL (Fin 2) (ZMod (l i))) (σ : G) (μ : TorsionCoordIndex l) :
    act ρ σ μ = ⟨μ.1, (ρ μ.1.1 σ).val *ᵥ μ.2⟩ := rfl

def Tw (u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))) (f : K → K) (α α' : Tp V l) : Prop :=
  ∀ i m, α'.1 i (u i *ᵥ m) = pm V V f (α.1 i m)

variable [∀ i, NeZero (l i)]
def TorsionCoordCombination (c : TorsionCoordIndex l → K) (α : Tp V l) : K := ∑ μ, c μ * co α μ

lemma yy_eq_apply_of_tw (hpm : T.PointMapAdditive) {G : Type} [Group G] (ρ : ∀ i, G →* GL (Fin 2) (ZMod (l i))) (σ : G) {f : K → K}
    (hf : Ok V f) {c : TorsionCoordIndex l → K} (hc : ∀ μ, c (act ρ σ μ) = f (c μ)) {α α' : Tp V l}
    (h : Tw (fun i => (ρ i σ).val) f α α') : TorsionCoordCombination c α' = f (TorsionCoordCombination c α) := by
  obtain ⟨φ, -, hφ⟩ := exists_injective_addMonoidHom_of_ok hpm hf
  obtain ⟨s, rfl, -⟩ := hf
  rw [TorsionCoordCombination, TorsionCoordCombination, map_sum, ← Equiv.sum_comp (act ρ σ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, hc]
  congr 1
  have := h μ.1.1 μ.2
  rw [← (hφ _).1] at this
  obtain ⟨⟨i, b⟩, m⟩ := μ
  cases b
  · exact (congrArg yc this).trans (hφ _).2.2
  · exact (congrArg xc this).trans (hφ _).2.1

omit [∀ i, NeZero (l i)] in
lemma exists_torsionBases_mulVec_gl (torsionBasisReduction_of : T.TorsionBasisReduction) [CharZero K] [IsAlgClosed K] (hl : ∀ i, (l i).Prime) (hV : V.Δ ≠ 0) (α : Tp V l)
    (u : ∀ i, GL (Fin 2) (ZMod (l i))) : ∃ α' : Tp V l, ∀ i m, α'.1 i m = α.1 i ((u i).val *ᵥ m) := by
  choose β h1 h2 using fun i => ((torsionBasisReduction_of.1 K V (l i) (hl i) hV).2.2 _ (α.2 i)).2.1 (u i)
  exact ⟨⟨β, h1⟩, h2⟩

omit [∀ i, NeZero (l i)] in
lemma exists_torsionBases_mulVec_det_one (torsionBasisReduction_of : T.TorsionBasisReduction) [CharZero K] [IsAlgClosed K] (hl : ∀ i, (l i).Prime) (hV : V.Δ ≠ 0) (α : Tp V l)
    (u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hu : ∀ i, (u i).det = 1) :
    ∃ α' : Tp V l, ∀ i m, α'.1 i m = α.1 i (u i *ᵥ m) :=
  exists_torsionBases_mulVec_gl torsionBasisReduction_of hl hV α fun i => Matrix.SpecialLinearGroup.toGL ⟨u i, hu i⟩

omit [∀ i, NeZero (l i)] in
lemma exists_tw (hpm : T.PointMapAdditive) (torsionBasisReduction_of : T.TorsionBasisReduction) [CharZero K] [IsAlgClosed K] (hl : ∀ i, (l i).Prime) (hV : V.Δ ≠ 0)
    {f : K → K} (hf : Ok V f) (u : ∀ i, GL (Fin 2) (ZMod (l i))) (α : Tp V l) :
    ∃ α' : Tp V l, Tw (fun i => (u i).val) f α α' := by
  obtain ⟨φ, hi, hφ⟩ := exists_injective_addMonoidHom_of_ok hpm hf
  choose g hg using fun i => (((torsionBasisReduction_of.1 K V (l i) (hl i) hV).2.2 _ (α.2 i)).2.2 φ hi).exists
  obtain ⟨α', h⟩ := exists_torsionBases_mulVec_gl torsionBasisReduction_of hl hV α fun i => g i * (u i)⁻¹
  refine ⟨α', fun i m => ?_⟩
  rw [h, ← (hφ _).1, hg, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]

omit [∀ i, NeZero (l i)] in
lemma finite_torsionBasisTuples (torsionBasisReduction_of : T.TorsionBasisReduction) [CharZero K] [IsAlgClosed K] (hl : ∀ i, (l i).Prime) (hV : V.Δ ≠ 0) :
    Finite (Tp V l) := by
  have := fun i => (torsionBasisReduction_of.1 K V (l i) (hl i) hV).2.1
  exact Finite.of_equiv _ (Equiv.subtypePiEquivPi (p := fun i β => IsTorsionBasis₂ V (l i) β)).symm

lemma exists_c (sep : T.EquivariantSeparatingFunctions) (torsionBasisReduction_of : T.TorsionBasisReduction) {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb]
    [IsAlgClosure F Fb] {ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))} (hL : Lev F Fb l ρ)
    {S : Type} [Finite S] (U : S → WeierstrassCurve Fb) (hU : ∀ s, (U s).Δ ≠ 0) :
    ∃ c : TorsionCoordIndex l → Fb, (∀ σ μ, c (act ρ σ μ) = σ (c μ)) ∧ ∀ s, Function.Injective (TorsionCoordCombination c : Tp (U s) l → Fb) := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have := fun s => finite_torsionBasisTuples torsionBasisReduction_of hL.prime (hU s)
  obtain ⟨N, hN, hρ⟩ := hL.opn
  obtain ⟨c, hc, hs⟩ := sep F Fb (TorsionCoordIndex l) (Σ s : S, {q : Tp (U s) l × Tp (U s) l // q.1 ≠ q.2}) (act ρ) N hN
    (fun σ hσ => Equiv.ext fun μ => by simp [act_apply, hρ σ hσ])
    (fun j => co j.2.1.1 - co j.2.1.2) (fun j h => j.2.2 (co_inj (sub_eq_zero.1 h)))
  refine ⟨c, hc, fun s α α' h => ?_⟩
  by_contra hne
  apply hs ⟨s, (α, α'), hne⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 h
end MoretBaillyTheory.TwistedCurvePlaneModel
end
end
section
open Polynomial EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurveLocalPoints
section gen
variable {F k k' : Type} [Field F] [Field k] [Field k']
def ev (r : F →+* k) (Φ : F[X][Y]) (a b : k) : k := (Φ.map (mapRingHom r)).evalEval a b

theorem ev_comp (r : F →+* k) (f : k →+* k') (Φ : F[X][Y]) (a b : k) :
    f (ev r Φ a b) = ev (f.comp r) Φ (f a) (f b) := by
  unfold ev
  rw [← Polynomial.map_mapRingHom_evalEval, Polynomial.map_map, mapRingHom_comp]

theorem ev_derivative_ne (r : F →+* k) {Φ Ψ : F[X][Y]} (h : Φ ∣ Ψ) (x y : k) (h0 : ev r Φ x y = 0)
    (h1 : ev r (derivative Ψ) x y ≠ 0) : ev r (derivative Φ) x y ≠ 0 := by
  obtain ⟨Q, rfl⟩ := h
  intro h2
  apply h1
  unfold ev at *
  rw [derivative_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, evalEval_add,
    evalEval_mul, evalEval_mul, h0, h2]
  simp

theorem bridge {Fb Ω : Type} [Field Fb] [Field Ω] (rF : F →+* Fb) (rk : F →+* k) (j : Fb →+* Ω) (f : k →+* Ω)
    (hj : j.comp rF = f.comp rk) (Φ : F[X][Y]) {x y : Fb} {x' y' : k} (hx : j x = f x') (hy : j y = f y') :
    j (ev rF Φ x y) = f (ev rk Φ x' y') := by
  rw [ev_comp, ev_comp, hj, hx, hy]

theorem bridge1 {Fb Ω : Type} [Field Fb] [Field Ω] (rF : F →+* Fb) (rk : F →+* k) (j : Fb →+* Ω) (f : k →+* Ω)
    (hj : j.comp rF = f.comp rk) (p : F[X]) {x : Fb} {x' : k} (hx : j x = f x') :
    j (eval₂ rF x p) = f (eval₂ rk x' p) := by
  rw [hom_eval₂, hom_eval₂, hj, hx]

def PlaneOpenSet (r : F →+* k) (W : WeierstrassCurve F[X]) (Ψ : F[X][Y]) (U : Set (k × k × k)) : Set (k × k) :=
  {p | (eval₂ r p.1 W.a₂, eval₂ r p.1 W.a₄, eval₂ r p.1 W.a₆) ∈ U ∧ eval₂ r p.1 W.Δ ≠ 0 ∧
    ev r (derivative Ψ) p.1 p.2 ≠ 0}
end gen

section top
variable {k : Type} [NontriviallyNormedField k]

theorem continuous_evalEval (P : k[X][Y]) : Continuous (fun q : k × k => P.evalEval q.1 q.2) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [evalEval_C]
    exact (Polynomial.continuous a).comp continuous_fst
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a h =>
    have : ∀ q : k × k, (C a * X ^ (n + 1) : k[X][Y]).evalEval q.1 q.2 =
        (C a * X ^ n : k[X][Y]).evalEval q.1 q.2 * q.2 := by
      intro q
      rw [pow_succ, ← mul_assoc, evalEval_mul, evalEval_X]
    simp only [this]
    exact h.mul continuous_snd

theorem continuous_eval₂ {F : Type} [Field F] (r : F →+* k) (p : F[X]) : Continuous (fun x : k => eval₂ r x p) := by
  simp only [← eval_map]
  exact Polynomial.continuous _

theorem isOpen_planeOpenSet {F : Type} [Field F] (r : F →+* k) (W : WeierstrassCurve F[X]) (Ψ : F[X][Y])
    {U : Set (k × k × k)} (hU : IsOpen U) : IsOpen (PlaneOpenSet r W Ψ U) := by
  have c1 : ∀ p : F[X], Continuous (fun q : k × k => eval₂ r q.1 p) := fun p =>
    (continuous_eval₂ r p).comp continuous_fst
  have o1 : IsOpen {q : k × k | (eval₂ r q.1 W.a₂, eval₂ r q.1 W.a₄, eval₂ r q.1 W.a₆) ∈ U} :=
    hU.preimage ((c1 _).prodMk ((c1 _).prodMk (c1 _)))
  have o2 : IsOpen {q : k × k | eval₂ r q.1 W.Δ ≠ 0} := isOpen_ne_fun (c1 _) continuous_const
  have o3 : IsOpen {q : k × k | ev r (derivative Ψ) q.1 q.2 ≠ 0} :=
    isOpen_ne_fun (continuous_evalEval _) continuous_const
  exact o1.inter (o2.inter o3)
end top

section nc
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]

theorem exists_normal (a b : Fb) : ∃ N : IntermediateField F Fb, FiniteDimensional F N ∧ Normal F N ∧
    a ∈ N ∧ b ∈ N ∧ ∀ T : IntermediateField F Fb, (∀ τ : Fb ≃ₐ[F] Fb, τ a ∈ T ∧ τ b ∈ T) → N ≤ T := by
  have hn : Normal F Fb := IsAlgClosure.normal F Fb
  have ha : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  let K : IntermediateField F Fb := IntermediateField.adjoin F {a, b}
  have hK : FiniteDimensional F K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact Algebra.IsIntegral.isIntegral x
  have hKa : a ∈ K := IntermediateField.subset_adjoin F _ (by simp)
  have hKb : b ∈ K := IntermediateField.subset_adjoin F _ (by simp)
  have hle : K ≤ IntermediateField.normalClosure F K Fb := K.le_normalClosure
  refine ⟨IntermediateField.normalClosure F K Fb, inferInstance, inferInstance, hle hKa, hle hKb, ?_⟩
  intro T hT
  rw [IntermediateField.normalClosure_def'']
  refine iSup_le fun τ => ?_
  rw [IntermediateField.map_le_iff_le_comap]
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with rfl | rfl
  · exact (hT τ).1
  · exact (hT τ).2
end nc

section loc
variable {F Fb k Ω : Type} [Field F] [Field Fb] [Field k] [Field Ω] [Algebra F Fb] [Algebra F k] [Algebra k Ω]

theorem local_pt (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x))
    (W : WeierstrassCurve F[X]) (Φ Ψ : F[X][Y]) (hd : Φ ∣ Ψ) (U : Set (k × k × k)) (t : F) (b : Fb) (bv : k)
    (hb : j b = algebraMap k Ω bv) (h0 : ev2 Φ (algebraMap F Fb t) b = 0)
    (h1 : ev2 (derivative Ψ) (algebraMap F Fb t) b ≠ 0) (hΔ : (spc Fb W (algebraMap F Fb t)).Δ ≠ 0)
    (hU : (algebraMap F k (W.a₂.eval t), algebraMap F k (W.a₄.eval t), algebraMap F k (W.a₆.eval t)) ∈ U) :
    ∃ p ∈ PlaneOpenSet (algebraMap F k) W Ψ U, (Φ.map (mapRingHom (algebraMap F k))).evalEval p.1 p.2 = 0 ∧
      (derivative (Φ.map (mapRingHom (algebraMap F k)))).evalEval p.1 p.2 ≠ 0 := by
  have hjr : j.comp (algebraMap F Fb) = (algebraMap k Ω).comp (algebraMap F k) := RingHom.ext hj
  have ht : j (algebraMap F Fb t) = algebraMap k Ω (algebraMap F k t) := hj t
  have e0 : ev (algebraMap F k) Φ (algebraMap F k t) bv = 0 := by
    apply (algebraMap k Ω).injective
    rw [map_zero, ← bridge _ _ j _ hjr Φ ht hb]
    have h : ev (algebraMap F Fb) Φ (algebraMap F Fb t) b = 0 := h0
    rw [h, map_zero]
  have e1 : ev (algebraMap F k) (derivative Ψ) (algebraMap F k t) bv ≠ 0 := by
    intro h
    apply h1
    apply j.injective
    have h' := bridge _ _ j _ hjr (derivative Ψ) ht hb
    rw [h, map_zero] at h'
    rw [map_zero]
    exact h'
  have e2 := ev_derivative_ne (algebraMap F k) hd _ _ e0 e1
  have e3 : eval₂ (algebraMap F k) (algebraMap F k t) W.Δ ≠ 0 := by
    intro h
    apply hΔ
    rw [spc, WeierstrassCurve.map_Δ]
    apply j.injective
    have h' := bridge1 _ _ j _ hjr W.Δ ht
    rw [h, map_zero] at h'
    rw [map_zero]
    exact h'
  refine ⟨(algebraMap F k t, bv), ⟨?_, e3, e1⟩, e0, ?_⟩
  · simp only [eval₂_at_apply]
    exact hU
  · rw [derivative_map]
    exact e2
end loc

theorem core (mb : MoretBaillyPop) (gi : T.GeometricIrreducibilityAndFamily) (poly : T.TwistedCurvePlaneModel₂)
    (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
    (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
    [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v)
    (D : S → Set (Fb ≃ₐ[F] Fb)) (hI : ¬ IsSquare (-1 : F))
    (hd : DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x))
    (hj : ∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x))
    (hinv : ∀ v x, (∀ σ ∈ D v, σ x = x) → j v x ∈ Set.range (algebraMap (k v) (Ω v)))
    (W : WeierstrassCurve F[X]) (hfam : Fam W) (h2 : (spc Fb W 2).Δ ≠ 0) (h3 : (spc Fb W 3).Δ ≠ 0)
    (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod (l i))) (lev : Lev F Fb l ρ)
    (β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 2)) (hB : ∀ i, IsTorsionBasis₂ _ _ (β i))
    (hdet : ∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) (S₀ : Set S)
    (hS : ∀ v ∈ S₀, ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (l i)), g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ (β i) g σ (ρ i σ).val)
    (hN : ∀ v ∉ S₀, ∀ i (β₁ : (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 3)), IsTorsionBasis₂ _ _ β₁ →
      ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (l i)), g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ β₁ g σ (ρ i σ).val)
    (U : ∀ v, Set (k v × k v × k v)) (hUo : ∀ v, IsOpen (U v))
    (hU2 : ∀ v ∈ S₀, (algebraMap F (k v) (W.a₂.eval 2), algebraMap F (k v) (W.a₄.eval 2),
      algebraMap F (k v) (W.a₆.eval 2)) ∈ U v)
    (hU3 : ∀ v ∉ S₀, (algebraMap F (k v) (W.a₂.eval 3), algebraMap F (k v) (W.a₄.eval 3),
      algebraMap F (k v) (W.a₆.eval 3)) ∈ U v) :
    ∃ (N : IntermediateField F Fb) (A : WeierstrassCurve Fb), FiniteDimensional F N ∧ Normal F N ∧
    (∀ v, ∀ x ∈ N, j v x ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    A.a₁ = 0 ∧ A.a₃ = 0 ∧ A.Δ ≠ 0 ∧ A.a₂ ∈ N ∧ A.a₄ ∈ N ∧ A.a₆ ∈ N ∧
    (∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt A, IsTorsionBasis₂ A _ α ∧ ∀ σ ∈ N.fixingSubgroup, Eqv A α 1 σ (ρ i σ).val) ∧
    ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ p ∈ U v, j v (σ A.a₂) = algebraMap _ _ p.1 ∧ j v (σ A.a₄) = algebraMap _ _ p.2.1 ∧
      j v (σ A.a₆) = algebraMap _ _ p.2.2 := by
  obtain ⟨Φ, Ψ, hm, hirr, hdiv, hA, hb2, β₁, hβ₁, hb3⟩ := poly F Fb W hI hfam h2 h3 l ρ lev β hB hdet
  have t2 : algebraMap F Fb 2 = 2 := map_ofNat _ 2
  have t3 : algebraMap F Fb 3 = 3 := map_ofNat _ 3
  have hpts : ∀ v, ∃ p ∈ PlaneOpenSet (algebraMap F (k v)) W Ψ (U v),
      (Φ.map (mapRingHom (algebraMap F (k v)))).evalEval p.1 p.2 = 0 ∧
      (derivative (Φ.map (mapRingHom (algebraMap F (k v))))).evalEval p.1 p.2 ≠ 0 := by
    intro v
    by_cases hv : v ∈ S₀
    · choose g hg1 hg2 using hS v hv
      obtain ⟨b, e0, e1, e2⟩ := hb2 g hg1
      obtain ⟨bv, hbv⟩ := hinv v b (fun σ hσ => e2 σ (fun i => hg2 i σ hσ))
      exact local_pt (j v) (hj v) W Φ Ψ hdiv (U v) 2 b bv hbv.symm (by rw [t2]; exact e0) (by rw [t2]; exact e1)
        (by rw [t2]; exact h2) (hU2 v hv)
    · choose g hg1 hg2 using fun i => hN v hv i (β₁ i) (hβ₁ i)
      obtain ⟨b, e0, e1, e2⟩ := hb3 g hg1
      obtain ⟨bv, hbv⟩ := hinv v b (fun σ hσ => e2 σ (fun i => hg2 i σ hσ))
      exact local_pt (j v) (hj v) W Φ Ψ hdiv (U v) 3 b bv hbv.symm (by rw [t3]; exact e0) (by rw [t3]; exact e1)
        (by rw [t3]; exact h3) (hU3 v hv)
  obtain ⟨a, b, hab, hc⟩ := mb F Fb S k hd Φ hm (fun v => gi.1 F Fb Φ hm hirr (k v))
    (fun v => PlaneOpenSet (algebraMap F (k v)) W Ψ (U v)) (fun v => isOpen_planeOpenSet _ W Ψ (hUo v)) hpts
  have hjr : ∀ v, (j v).comp (algebraMap F Fb) = (algebraMap (k v) (Ω v)).comp (algebraMap F (k v)) :=
    fun v => RingHom.ext (hj v)
  have hjs : ∀ v (τ : Fb ≃ₐ[F] Fb), ((j v).comp (τ : Fb →+* Fb)).comp (algebraMap F Fb) =
      (algebraMap (k v) (Ω v)).comp (algebraMap F (k v)) := fun v τ => RingHom.ext fun x => by simp [hj]
  have conj : ∀ v (τ : Fb ≃ₐ[F] Fb), ∃ p ∈ PlaneOpenSet (algebraMap F (k v)) W Ψ (U v),
      j v (τ a) = algebraMap (k v) (Ω v) p.1 ∧ j v (τ b) = algebraMap (k v) (Ω v) p.2 := fun v τ =>
    hc v (Ω v) ((j v).comp (τ : Fb →+* Fb)) (fun x => RingHom.congr_fun (hjs v τ) x)
  obtain ⟨N, hfd, hnm, haN, hbN, hNle⟩ := exists_normal (F := F) a b
  have hcoef : ∀ p : F[X], eval₂ (algebraMap F Fb) a p ∈ N := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp
    | add p q hp hq => simpa [eval₂_add] using N.add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X]
      exact N.mul_mem h haN
  obtain ⟨v₀⟩ := ‹Nonempty S›
  obtain ⟨p₀, hp₀, q1, q2⟩ := hc v₀ (Ω v₀) (j v₀) (hj v₀)
  have hD : (spc Fb W a).Δ ≠ 0 := by
    rw [spc, WeierstrassCurve.map_Δ]
    intro h
    apply hp₀.2.1
    apply (algebraMap (k v₀) (Ω v₀)).injective
    rw [← bridge1 _ _ (j v₀) _ (hjr v₀) W.Δ q1, map_zero]
    have h' : eval₂ (algebraMap F Fb) a W.Δ = 0 := h
    rw [h', map_zero]
  have hP : ev2 (derivative Ψ) a b ≠ 0 := by
    intro h
    apply hp₀.2.2
    apply (algebraMap (k v₀) (Ω v₀)).injective
    rw [← bridge _ _ (j v₀) _ (hjr v₀) (derivative Ψ) q1 q2, map_zero]
    have h' : ev (algebraMap F Fb) (derivative Ψ) a b = 0 := h
    rw [h', map_zero]
  refine ⟨N, spc Fb W a, hfd, hnm, ?_, ?_, ?_, hD, hcoef _, hcoef _, hcoef _, ?_, ?_⟩
  · intro v x hx
    let T : IntermediateField F Fb := ((algebraMap (k v) (Ω v)).fieldRange.comap (j v)).toIntermediateField
      (fun y => ⟨algebraMap F (k v) y, (hj v y).symm⟩)
    have hT : ∀ y, j v y ∈ Set.range (algebraMap (k v) (Ω v)) → y ∈ T := fun y hy => hy
    have hTi : ∀ y, y ∈ T → j v y ∈ Set.range (algebraMap (k v) (Ω v)) := fun y hy => hy
    refine hTi x (hNle T (fun τ => ?_) hx)
    obtain ⟨p, _, e1, e2⟩ := conj v τ
    exact ⟨hT _ ⟨p.1, e1.symm⟩, hT _ ⟨p.2, e2.symm⟩⟩
  · show eval₂RingHom _ a W.a₁ = 0
    rw [hfam.a₁, map_zero]
  · show eval₂RingHom _ a W.a₃ = 0
    rw [hfam.a₃, map_zero]
  · intro i
    obtain ⟨α, hαB, hα⟩ := hA a b hD hab hP i
    refine ⟨α, hαB, fun σ hσ => hα σ ?_ ?_⟩
    · exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ a haN
    · exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ b hbN
  · intro v σ
    obtain ⟨p, hp, e1, _⟩ := conj v σ
    have e1' : ((j v).comp (σ : Fb →+* Fb)) a = algebraMap (k v) (Ω v) p.1 := e1
    exact ⟨(_, _, _), hp.1, bridge1 _ _ _ _ (hjs v σ) W.a₂ e1', bridge1 _ _ _ _ (hjs v σ) W.a₄ e1',
      bridge1 _ _ _ _ (hjs v σ) W.a₆ e1'⟩
end MoretBaillyTheory.TwistedCurveLocalPoints
end
end
