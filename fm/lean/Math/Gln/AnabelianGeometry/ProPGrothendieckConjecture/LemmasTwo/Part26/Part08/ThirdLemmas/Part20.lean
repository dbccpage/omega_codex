import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part16
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
def nearOneOnDisc (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (u y : F) : Prop := (∀ w, NormalizedValueCondition p w → w u ≤ 1 → w (y - 1) < 1) ∧
  ∀ V (b : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖b‖ ≤ 1 → V.valuation (u - algebraMap _ F b) < 1 → V.valuation y = 1
def isDiscFactorization (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (u x : F) (e : Qb p) (s : Multiset (Qb p)) (y : F) : Prop :=
  e ≠ 0 ∧ (∀ z ∈ s, ‖z‖ ≤ 1) ∧ nearOneOnDisc p u y ∧ x = algebraMap _ F e * (s.map fun z => u - algebraMap _ F z).prod * y
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w v : AbsoluteValue F ℝ} {u : F}
theorem val_eq_one_of_val_sub_one_lt (h : NormalizedValueCondition p w) {y : F} (l : w (y - 1) < 1) : w y = 1 := by
  have := h.1.add_eq_right_of_lt w.map_neg (by rwa [map_one] : w (y - 1) < w 1)
  rwa [sub_add_cancel, map_one] at this
theorem nearOneOnDisc_one : nearOneOnDisc p u (1 : F) := ⟨fun w _ _ => by simp, fun V _ _ _ _ => map_one _⟩
theorem nearOneOnDisc_mul {y y' : F} (a : nearOneOnDisc p u y) (b : nearOneOnDisc p u y') : nearOneOnDisc p u (y * y') :=
  ⟨fun w h l => by
    have e : y * y' - 1 = (y - 1) * y' + (y' - 1) := by ring
    rw [e]
    refine (h.1 _ _).trans_lt (max_lt ?_ (b.1 w h l))
    rw [map_mul, val_eq_one_of_val_sub_one_lt h (b.1 w h l), mul_one]
    exact a.1 w h l, fun V c pl c1 l => by rw [map_mul, a.2 V c pl c1 l, b.2 V c pl c1 l, one_mul]⟩
theorem nearOneOnDisc_inv {y : F} (a : nearOneOnDisc p u y) : nearOneOnDisc p u y⁻¹ :=
  ⟨fun w h l => by
    have y1 := val_eq_one_of_val_sub_one_lt h (a.1 w h l)
    have y0 : y ≠ 0 := fun o => by simp [o] at y1
    have e : y⁻¹ - 1 = -(y - 1) * y⁻¹ := by field_simp; ring
    rw [e, map_mul, w.map_neg, map_inv₀, y1, inv_one, mul_one]
    exact a.1 w h l, fun V c pl c1 l => by rw [map_inv₀, a.2 V c pl c1 l, inv_one]⟩
theorem valuation_algebraMap_eq_one_of_pl {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (c0 : c ≠ 0) : V.valuation (algebraMap _ F c) = 1 := by
  have k : ∀ c : Qb p, V.valuation (algebraMap _ F c) ≤ 1 := fun c => (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap c))
  refine le_antisymm (k c) ?_
  have e : V.valuation (algebraMap _ F c) * V.valuation (algebraMap _ F c⁻¹) = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel₀ c0, map_one, map_one]
  calc 1 = V.valuation (algebraMap _ F c) * V.valuation (algebraMap _ F c⁻¹) := e.symm
    _ ≤ V.valuation (algebraMap _ F c) * 1 := mul_le_mul' le_rfl (k _)
    _ = _ := mul_one _
theorem valuation_sub_eq_one_of_ne₂ {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {b z : Qb p} (l : V.valuation (u - algebraMap _ F b) < 1) (n : b ≠ z) : V.valuation (u - algebraMap _ F z) = 1 := by
  have e : u - algebraMap _ F z = (u - algebraMap _ F b) + algebraMap _ F (b - z) := by rw [map_sub]; ring
  have c1 := valuation_algebraMap_eq_one_of_pl (F := F) pl (sub_ne_zero.2 n)
  rw [e, V.valuation.map_add_eq_of_lt_right (l.trans_eq c1.symm), c1]
theorem nearOneOnDisc_linear_of_one_lt_norm {z : Qb p} (hz : 1 < ‖z‖) : nearOneOnDisc p u ((u - algebraMap _ F z) * algebraMap _ F (-z)⁻¹) := by
  have z0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
  have a0 : algebraMap (Qb p) F z ≠ 0 := by simpa using z0
  refine ⟨fun w h l => ?_, fun V b pl b1 l => ?_⟩
  · have e : (u - algebraMap _ F z) * algebraMap _ F (-z)⁻¹ - 1 = u * algebraMap _ F (-z)⁻¹ := by
      rw [map_inv₀, map_neg]; field_simp; ring
    rw [e, map_mul, h.2, norm_inv, norm_neg]
    calc w u * ‖z‖⁻¹ ≤ 1 * ‖z‖⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hz
  · rw [map_mul, valuation_sub_eq_one_of_ne₂ pl l (fun o => (o ▸ b1).not_gt hz), valuation_algebraMap_eq_one_of_pl pl (inv_ne_zero (neg_ne_zero.2 z0)), one_mul]
theorem isDiscFactorization_mul {x x' y y' : F} {e e' : Qb p} {s s' : Multiset (Qb p)} : isDiscFactorization p u x e s y → isDiscFactorization p u x' e' s' y' → isDiscFactorization p u (x * x') (e * e') (s + s') (y * y') := by
  rintro ⟨e0, hs, hy, rfl⟩ ⟨e0', hs', hy', rfl⟩
  refine ⟨mul_ne_zero e0 e0', fun z hz => (Multiset.mem_add.1 hz).elim (hs z) (hs' z), nearOneOnDisc_mul hy hy', ?_⟩
  rw [Multiset.map_add, Multiset.prod_add, map_mul]; ring
theorem exists_isDiscFactorization (t : Transcendental (Qb p) u) {f : F} (m : f ∈ (Qb p)⟮u⟯)
    (r : ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧ f ∈ V) (f0 : f ≠ 0) : ∃ e s y, isDiscFactorization p u f e s y := by
  obtain ⟨P, Q, q, e, z⟩ := exists_fraction_roots_outside_disc t m r
  have lin : ∀ y : Qb p, 1 < ‖y‖ → isDiscFactorization p u (u - algebraMap _ F y) (-y) 0 ((u - algebraMap _ F y) * algebraMap _ F (-y)⁻¹) := fun y l => by
    have y0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans l)
    have a0 : algebraMap (Qb p) F (-y) ≠ 0 := by simpa using y0
    refine ⟨neg_ne_zero.2 y0, by simp, nearOneOnDisc_linear_of_one_lt_norm l, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one, map_inv₀, mul_left_comm, mul_inv_cancel₀ a0, mul_one]
  have hP := aeval_induction_on_roots (u := u) P (fun x => x = 0 ∨ ∃ e s y, isDiscFactorization p u x e s y) (fun a b ha hb => by
      rcases ha with rfl | ⟨e, s, y, ha⟩
      · simp
      rcases hb with rfl | ⟨e', s', y', hb⟩
      · simp
      exact .inr ⟨_, _, _, isDiscFactorization_mul ha hb⟩)
    (fun c => by
      by_cases c0 : c = 0
      · simp [c0]
      · exact .inr ⟨c, 0, 1, c0, by simp, nearOneOnDisc_one, by simp⟩)
    fun y _ => .inr (by
      rcases le_or_gt ‖y‖ 1 with l | l
      · exact ⟨1, {y}, 1, one_ne_zero, by simpa using l, nearOneOnDisc_one, by simp⟩
      · exact ⟨_, _, _, lin y l⟩)
  have hQ := aeval_induction_on_roots (u := u) Q (fun x => x = 0 ∨ ∃ e y, isDiscFactorization p u x e 0 y) (fun a b ha hb => by
      rcases ha with rfl | ⟨e, y, ha⟩
      · simp
      rcases hb with rfl | ⟨e', y', hb⟩
      · simp
      exact .inr ⟨_, _, by simpa using isDiscFactorization_mul ha hb⟩)
    (fun c => by
      by_cases c0 : c = 0
      · simp [c0]
      · exact .inr ⟨c, 1, c0, by simp, nearOneOnDisc_one, by simp⟩)
    fun y hy => .inr ⟨_, _, lin y (z y hy)⟩
  have q0 : aeval u Q ≠ 0 := fun o => q (transcendental_iff.1 t Q o)
  obtain ⟨e₂, y₂, h₂, -, u₂, E₂⟩ := hQ.resolve_left q0
  obtain ⟨e₁, s, y₁, h₁, hs, u₁, E₁⟩ := hP.resolve_left (e ▸ mul_ne_zero f0 q0)
  refine ⟨e₁ * e₂⁻¹, s, y₁ * y₂⁻¹, mul_ne_zero h₁ (inv_ne_zero h₂), hs, nearOneOnDisc_mul u₁ (nearOneOnDisc_inv u₂), ?_⟩
  rw [eq_div_of_mul_eq q0 e, E₁, E₂, Multiset.map_zero, Multiset.prod_zero, mul_one, map_mul, map_inv₀, div_eq_mul_inv, mul_inv]
  ring
variable {x x₀ y y₀ : F} {e e₀ : Qb p} {s s₀ : Multiset (Qb p)}
theorem gs_prod_linear_eq_one (g : LiesOverDiscBoundary p v u) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : v (s.map fun z => u - algebraMap _ F z).prod = 1 := by
  refine Multiset.prod_induction (fun x => v x = 1) _ (fun a b ha hb => by rw [map_mul, ha, hb, one_mul]) (map_one v) fun a h => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
  rw [g.2, max_eq_left (hs z hz)]
theorem pow_card_le_abs_prod_linear {r : ℝ} (h : LiesOverDiscRadiusGe p w u r) (s : Multiset (Qb p)) : r ^ s.card ≤ w (s.map fun z => u - algebraMap _ F z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, map_mul, pow_succ']
    exact mul_le_mul (h.2.2.2 z) ih (pow_nonneg h.2.2.1.le _) (w.nonneg _)
theorem norm_mul_pow_card_le_of_isDiscFactorization {r : ℝ} (f : isDiscFactorization p u x e s y) (h : LiesOverDiscRadiusGe p w u r) : ‖e‖ * r ^ s.card ≤ w x := by
  obtain ⟨-, -, hy, rfl⟩ := f
  rw [map_mul, map_mul, h.1.2, val_eq_one_of_val_sub_one_lt h.1 (hy.1 w h.1 h.2.1), mul_one]
  exact mul_le_mul_of_nonneg_left (pow_card_le_abs_prod_linear h s) (norm_nonneg _)
theorem abs_eq_norm_of_isDiscFactorization (f : isDiscFactorization p u x e s y) (g : LiesOverDiscBoundary p v u) : v x = ‖e‖ := by
  obtain ⟨-, hs, hy, rfl⟩ := f
  rw [map_mul, map_mul, g.1.2, gs_prod_linear_eq_one g hs, val_eq_one_of_val_sub_one_lt g.1 (hy.1 v g.1 (valuation_gaussParameter_eq_one g).le), mul_one, mul_one]
theorem mem_of_valuation_lt_one_of_isDiscFactorization (f : isDiscFactorization p u x e s y) {V : ValuationSubring F} {b : Qb p} (pl : IsPlaceTrivialOnConstants (Qb p) V) (b1 : ‖b‖ ≤ 1) (l : V.valuation (u - algebraMap _ F b) < 1) (lx : V.valuation x < 1) : b ∈ s := by
  by_contra nb
  obtain ⟨e0, hs, hy, rfl⟩ := f
  have : V.valuation (s.map fun z => u - algebraMap _ F z).prod = 1 := by
    refine Multiset.prod_induction (fun x => V.valuation x = 1) _ (fun a b ha hb => by rw [map_mul, ha, hb, one_mul]) (map_one _) fun a h => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
    exact valuation_sub_eq_one_of_ne₂ pl l fun o => nb (o ▸ hz)
  rw [map_mul, map_mul, valuation_algebraMap_eq_one_of_pl pl e0, this, hy.2 V b pl b1 l, one_mul, one_mul] at lx
  exact lx.false
theorem hasNoPoleOverDisc_of_isDiscFactorization (f : isDiscFactorization p u x e s y) : HasNoPoleOverDisc p u x := fun V c pl c1 l => by
  obtain ⟨e0, hs, hy, rfl⟩ := f
  have k : ∀ c : Qb p, algebraMap _ F c ∈ V := fun c => pl.2 _ (isAlgebraic_algebraMap c)
  have uv : u ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) (k c)
  refine mul_mem (mul_mem (k e) (Multiset.prod_induction (· ∈ V) _ (fun _ _ => mul_mem) (one_mem V) fun a h => ?_)) ((V.valuation_le_one_iff _).1 (hy.2 V c pl c1 l).le)
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 h
  exact sub_mem uv (k z)
theorem aeval_prod_X_sub_C_multiset (s : Multiset (Qb p)) : aeval u (s.map fun z => X - C z).prod = (s.map fun z => u - algebraMap _ F z).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
theorem norm_eq_and_card_le_of_abs_sub_lt (g : LiesOverDiscBoundary p v u) (cf : ∀ P : (Qb p)[X], v (aeval u P) < 1 → ∀ i, ‖P.coeff i‖ < 1) (f : isDiscFactorization p u x e s y) (f₀ : isDiscFactorization p u x₀ e₀ s₀ y₀) (l : v (x - x₀) < v x₀) :
    ‖e‖ = ‖e₀‖ ∧ s.card ≤ s₀.card := by
  have ee : ‖e‖ = ‖e₀‖ := by
    rw [← abs_eq_norm_of_isDiscFactorization f g, ← abs_eq_norm_of_isDiscFactorization f₀ g]
    have := g.1.1.add_eq_right_of_lt v.map_neg l
    rwa [sub_add_cancel] at this
  refine ⟨ee, not_lt.1 fun c => ?_⟩
  have n0 : 0 < ‖e₀‖ := norm_pos_iff.2 f₀.1
  have a0 : algebraMap (Qb p) F e₀ ≠ 0 := by simpa using f₀.1
  rw [abs_eq_norm_of_isDiscFactorization f₀ g] at l
  obtain ⟨-, hs, hy, rfl⟩ := f
  obtain ⟨-, hs₀, hy₀, rfl⟩ := f₀
  have vu := (valuation_gaussParameter_eq_one g).le
  let U : (Qb p)[X] := C (e / e₀) * (s.map fun z => X - C z).prod - (s₀.map fun z => X - C z).prod
  have aU : aeval u U = algebraMap _ F (e / e₀) * (s.map fun z => u - algebraMap _ F z).prod - (s₀.map fun z => u - algebraMap _ F z).prod := by
    simp only [U, map_sub, map_mul, aeval_C, aeval_prod_X_sub_C_multiset]
  have gm := gs_prod_linear_eq_one g hs
  have gm₀ := gs_prod_linear_eq_one g hs₀
  generalize (s.map fun z => u - algebraMap _ F z).prod = m at gm aU l
  generalize (s₀.map fun z => u - algebraMap _ F z).prod = m₀ at gm₀ aU l
  have d : aeval u U = (algebraMap _ F e * m * y - algebraMap _ F e₀ * m₀ * y₀) * (algebraMap _ F e₀)⁻¹ + (-(algebraMap _ F (e / e₀) * m * (y - 1)) + m₀ * (y₀ - 1)) := by
    rw [aU, map_div₀]; field_simp; ring
  have ne : ‖e / e₀‖ = 1 := by rw [norm_div, ee, div_self n0.ne']
  have sm : v (aeval u U) < 1 := by
    rw [d]
    refine (g.1.1 _ _).trans_lt (max_lt ?_ ((g.1.1 _ _).trans_lt (max_lt ?_ ?_)))
    · rw [map_mul, map_inv₀, g.1.2, ← div_eq_mul_inv, div_lt_one n0]; exact l
    · rw [v.map_neg, map_mul, map_mul, g.1.2, ne, gm, one_mul, one_mul]; exact hy.1 v g.1 vu
    · rw [map_mul, gm₀, one_mul]; exact hy₀.1 v g.1 vu
  have c1 : (s.map fun z => X - C z).prod.coeff s.card = 1 := by
    have := (monic_multiset_prod_of_monic s (fun z : Qb p => X - C z) fun z _ => monic_X_sub_C z).coeff_natDegree
    rwa [natDegree_multiset_prod_X_sub_C_eq_card] at this
  have c2 : (s₀.map fun z => X - C z).prod.coeff s.card = 0 := coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])
  have := cf U sm s.card
  rw [coeff_sub, coeff_C_mul, c1, c2, mul_one, sub_zero, ne] at this
  exact this.false
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
