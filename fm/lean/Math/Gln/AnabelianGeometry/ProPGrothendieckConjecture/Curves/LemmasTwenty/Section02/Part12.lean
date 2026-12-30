import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField PowerSeries ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} {Γ : Subalgebra (Qb p) (F × (Qb p)⟦X⟧)}
theorem le_of_mul_pow_eq_pow_of_lt_one {G : Type} [LinearOrderedCommGroupWithZero G] {a t : G} {m n : ℕ} (t0 : t ≠ 0) (t1 : t < 1) (e : a * t ^ m = t ^ n) : (a ≤ 1 → m ≤ n) ∧ (a < 1 → a ≤ t) := by
  have o := zero_lt_iff.2 t0
  refine ⟨fun h => (pow_le_pow_iff_right_of_lt_one₀ o t1).1 (e ▸ mul_le_of_le_one_left' h), fun h => ?_⟩
  have : m < n := (pow_lt_pow_iff_right_of_lt_one₀ o t1).1 (e ▸ mul_lt_of_lt_one_left (pow_pos o m) h)
  rw [← mul_le_mul_iff_left₀ (pow_pos o m), e, ← pow_succ']
  exact (pow_le_pow_iff_right_of_lt_one₀ o t1).2 this
theorem exists_valuationSubring_valuation_lt_one (B : Subring F) {t : F} (m : t ∈ B) (h : ∀ x ∈ B, x * t ≠ 1) : ∃ V : ValuationSubring F, (∀ x ∈ B, x ∈ V) ∧ V.valuation t < 1 := by
  obtain ⟨V, a, b⟩ := (Ideal.span {(⟨t, m⟩ : B)}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨x, o⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 e)
    exact h x x.2 (congrArg Subtype.val o)
  exact ⟨V, a, V.mem_nonunits_iff.1 (b ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
namespace h0G
variable (H : h0G v L s Γ)
include H
theorem sA : s ∈ h0A Γ := fst_mem_expansionRing H.sx h0_X
theorem s0 : s ≠ 0 := fun e => by simpa [e] using H.vs
theorem aL {a} (m : a ∈ h0A Γ) : a ∈ L ∧ v a ≤ 1 := by
  obtain ⟨z, ⟨a, b⟩, rfl⟩ := m
  exact ⟨H.mem z a, H.le1 z a b⟩
theorem lin (c : Qb p) : (s - algebraMap _ F c, X - C c) ∈ Γ := sub_mem H.sx (h0_cG c)
theorem pG (l : Multiset (Qb p)) : (h0P s l, h0P X l) ∈ Γ := by
  induction l using Multiset.induction_on with
  | empty => rw [h0_zero, h0_zero]; exact one_mem Γ
  | cons c l h => rw [h0_cons, h0_cons]; exact mul_mem (H.lin c) h
theorem pA (l : Multiset (Qb p)) (h : ∀ c ∈ l, ‖c‖ < 1) : h0P s l ∈ h0A Γ := multiset_prod_mem _ fun y m => by
  obtain ⟨c, o, rfl⟩ := Multiset.mem_map.1 m
  exact sub_mem H.sA (algebraMap_mem_expansionRing (h c o).le)
theorem pv (l : Multiset (Qb p)) (h : ∀ c ∈ l, ‖c‖ < 1) : ∃ (n : ℕ) (w : F), v (w - 1) < 1 ∧ h0P s l = s ^ n * w := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨0, 1, by simp, by simp [h0_zero]⟩
  | cons c l k =>
    obtain ⟨n, w, a, b⟩ := k fun c m => h c (Multiset.mem_cons_of_mem m)
    have := H.s0
    refine ⟨n + 1, w - 1 + -(algebraMap _ F c / s * w) + 1, ?_, by rw [h0_cons, b]; field_simp; ring⟩
    rw [add_sub_cancel_right]
    refine (H.na _ _).trans_lt (max_lt a ?_)
    simpa [H.vs, H.vc, abv_eq_one_of_abv_sub_one_lt_one H.na a] using h c (Multiset.mem_cons_self c l)
theorem p1 (l : Multiset (Qb p)) (h : ∀ c ∈ l, ‖c‖ < 1) : v (h0P s l) = 1 := by
  obtain ⟨n, w, a, b⟩ := H.pv l h
  simp [b, H.vs, abv_eq_one_of_abv_sub_one_lt_one H.na a]
theorem l0 {c : Qb p} (h : ‖c‖ < 1) : s - algebraMap _ F c ≠ 0 := fun e => h.ne (by rw [← H.vc, ← sub_eq_zero.1 e, H.vs])
theorem div {z} (a : z ∈ Γ) (b : z.2 ∈ h0R p) {c : Qb p} (h : ‖c‖ < 1) : ∃ d, HasSum (fun n => coeff n z.2 * c ^ n) d ∧ ∃ g ∈ h0A Γ, z.1 - algebraMap _ F d = (s - algebraMap _ F c) * g := by
  obtain ⟨d, g, m, e⟩ := h0_div b h
  refine ⟨d, e ▸ h0_sum m h (e ▸ b), _, fst_mem_expansionRing (H.can ((z.1 - algebraMap _ F d) / (s - algebraMap _ F c), g) _ (H.lin c) (H.l0 h) ?_) m, (mul_div_cancel₀ _ (H.l0 h)).symm⟩
  convert sub_mem a (h0_cG d) using 1
  exact Prod.ext (div_mul_cancel₀ _ (H.l0 h)) (by simp [e, mul_comm])
theorem fac {z} (a : z ∈ Γ) (b : z.2 ∈ h0R p) (o : z.1 ≠ 0) : ∃ (n : ℕ) (l : Multiset (Qb p)), ∃ u ∈ h0A Γ, u⁻¹ ∈ h0A Γ ∧ v u = 1 ∧ (∀ c ∈ l, ‖c‖ < 1) ∧ (∀ k, ‖coeff k z.2‖ ≤ ‖coeff n z.2‖) ∧
    z.1 = algebraMap _ F (coeff n z.2) * h0P s l * u := by
  have o' := mt (H.fn z a).2 o
  obtain ⟨n, l, u, um, w, wm, e, h, k, q⟩ := h0_fac b o'
  have g := mul_mem (h0_cG (coeff n z.2)) (H.pG l)
  have g0 := mt (H.fn _ g).1 (left_ne_zero_of_mul (q ▸ o'))
  have u0 := div_ne_zero o g0
  have g1 := H.can (_, u) _ g g0 (by convert a using 1; exact Prod.ext (div_mul_cancel₀ _ g0) ((mul_comm _ _).trans q.symm))
  have g2 := H.can (_, w) _ g1 u0 (by convert one_mem Γ using 1; exact Prod.ext (inv_mul_cancel₀ u0) ((mul_comm _ _).trans e))
  refine ⟨n, l, _, fst_mem_expansionRing g1 um, fst_mem_expansionRing g2 wm, le_antisymm (H.le1 _ g1 um) ?_, h, k, (mul_div_cancel₀ _ g0).symm⟩
  have := H.le1 _ g2 wm
  rwa [map_inv₀, inv_le_one₀ (v.pos u0)] at this
theorem isGreatest_norm_coeff_of_mem_graph {z} (a : z ∈ Γ) (b : z.2 ∈ h0R p) : IsGreatest (Set.range fun n => ‖coeff n z.2‖) (v z.1) := by
  by_cases o : z.1 = 0
  · simp [o, (H.fn z a).1 o]
  obtain ⟨n, l, u, -, -, u1, h, k, e⟩ := H.fac a b o
  rw [e, map_mul, map_mul, u1, H.p1 l h, H.vc, mul_one, mul_one]
  exact ⟨⟨n, rfl⟩, by rintro _ ⟨i, rfl⟩; exact k i⟩
theorem str {a} (m : a ∈ L) (o : a ≠ 0) : ∃ (c : Qb p) (l l' : Multiset (Qb p)), ∃ u ∈ h0A Γ, u⁻¹ ∈ h0A Γ ∧ v u = 1 ∧ v a = ‖c‖ ∧ (∀ c ∈ l, ‖c‖ < 1) ∧ (∀ c ∈ l', ‖c‖ < 1) ∧
    a * h0P s l' = algebraMap _ F c * h0P s l * u := by
  obtain ⟨y, y1, z, z1, y2, z2, y0, e⟩ := H.cov a m
  obtain ⟨n, l, u, u1, u2, u3, h, -, q⟩ := H.fac z1 z2 (e ▸ mul_ne_zero o y0)
  obtain ⟨n', l', w, w1, w2, w3, h', -, q'⟩ := H.fac y1 y2 y0
  have k : a * h0P s l' = algebraMap _ F (coeff n z.2 / coeff n' y.2) * h0P s l * (u * w⁻¹) := by
    rw [q'] at y0
    have := right_ne_zero_of_mul y0
    have := left_ne_zero_of_mul (left_ne_zero_of_mul y0)
    rw [q, q'] at e
    rw [map_div₀]
    field_simp
    linear_combination e
  have v1 : v (u * w⁻¹) = 1 := by simp [u3, w3]
  refine ⟨_, l, l', _, mul_mem u1 w2, by rw [mul_inv, inv_inv]; exact mul_mem u2 w1, v1, ?_, h, h', k⟩
  simpa only [map_mul v, v1, H.p1 l h, H.p1 l' h', H.vc, mul_one, u3, w3, map_inv₀, inv_one] using congrArg v k
theorem stw {a} (m : a ∈ L) (o : v a = 1) : ∃ (n n' : ℕ) (w : F), ∃ u ∈ h0A Γ, u⁻¹ ∈ h0A Γ ∧ v u = 1 ∧ v (w - 1) < 1 ∧ a * s ^ n' = s ^ n * u * w := by
  obtain ⟨c, l, l', u, u1, u2, u3, c1, h, h', e⟩ := H.str m fun e => by simp [e] at o
  obtain ⟨n, w, a, b⟩ := H.pv l h
  obtain ⟨n', w', a', b'⟩ := H.pv l' h'
  have v1 := abv_eq_one_of_abv_sub_one_lt_one H.na a'
  have w0 : w' ≠ 0 := fun e => by simp [e] at v1
  rw [o] at c1
  refine ⟨n, n', w / w', _, mul_mem (algebraMap_mem_expansionRing c1.ge) u1, by rw [mul_inv, ← map_inv₀]; exact mul_mem (algebraMap_mem_expansionRing (by simp [← c1])) u2, by rw [map_mul, H.vc, ← c1, u3, mul_one], ?_, ?_⟩
  · rw [div_sub_one w0, map_div₀, v1, div_one, show w - w' = w - 1 + -(w' - 1) by ring]
    exact (H.na _ _).trans_lt (max_lt a (by rwa [v.map_neg]))
  · rw [b, b'] at e
    field_simp
    linear_combination e
theorem exW : ∃ W : ValuationSubring F, (∀ a ∈ h0A Γ, a ∈ W) ∧ (∀ a, v a < 1 → a ∈ W) ∧ W.valuation s < 1 := by
  let B : Subring F :=
    { carrier := {a | ∃ b ∈ h0A Γ, v (a - b) < 1}
      mul_mem' := fun {x y} ⟨a, m, h⟩ ⟨b, n, k⟩ => ⟨a * b, mul_mem m n, by
        have y1 : v y ≤ 1 := sub_add_cancel y b ▸ (H.na _ _).trans (max_le k.le (H.aL n).2)
        rw [show x * y - a * b = (x - a) * y + (y - b) * a by ring]
        refine (H.na _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
        exacts [mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h y1, mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) k (H.aL m).2]⟩
      add_mem' := fun {x y} ⟨a, m, h⟩ ⟨b, n, k⟩ => ⟨a + b, add_mem m n, by
        rw [add_sub_add_comm]
        exact (H.na _ _).trans_lt (max_lt h k)⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨a, m, h⟩ => ⟨-a, neg_mem m, by rwa [← neg_sub', v.map_neg]⟩ }
  obtain ⟨W, a, b⟩ := exists_valuationSubring_valuation_lt_one B (t := s) ⟨s, H.sA, by simp⟩ (by
    rintro x ⟨_, ⟨z, ⟨m, n⟩, rfl⟩, h⟩ e
    have := (H.isGreatest_norm_coeff_of_mem_graph (sub_mem (one_mem Γ) (mul_mem H.sx m)) (sub_mem (one_mem _) (mul_mem h0_X n))).2 ⟨0, rfl⟩
    refine h.not_ge ?_
    rw [← mul_one (v _), ← H.vs, ← map_mul, sub_mul, e, H.vs, mul_comm]
    simpa using this)
  exact ⟨W, fun x m => a x ⟨x, m, by simp⟩, fun x m => a x ⟨0, zero_mem _, by simpa using m⟩, b⟩
theorem exV {c : Qb p} (h : ‖c‖ < 1) : ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ (∀ a ∈ h0A Γ, a ∈ V) ∧ V.valuation (s - algebraMap _ F c) < 1 := by
  let B : Subring F :=
    { carrier := {a | ∃ d : Qb p, d ≠ 0 ∧ ‖d‖ ≤ 1 ∧ algebraMap _ F d * a ∈ h0A Γ}
      mul_mem' := fun ⟨a, m, h, u⟩ ⟨b, n, k, w⟩ => ⟨a * b, mul_ne_zero m n, by rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) k, by rw [map_mul, mul_mul_mul_comm]; exact mul_mem u w⟩
      add_mem' := fun {x y} ⟨a, m, h, u⟩ ⟨b, n, k, w⟩ => ⟨a * b, mul_ne_zero m n, by rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) k, by
        convert add_mem (mul_mem u (algebraMap_mem_expansionRing k)) (mul_mem w (algebraMap_mem_expansionRing h)) using 1
        rw [map_mul]
        ring⟩
      one_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
      zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
      neg_mem' := fun ⟨a, m, h, u⟩ => ⟨a, m, h, by rw [mul_neg]; exact neg_mem u⟩ }
  have i : ∀ x ∈ h0A Γ, x ∈ B := fun x m => ⟨1, one_ne_zero, by simp, by simpa using m⟩
  obtain ⟨V, a, b⟩ := exists_valuationSubring_valuation_lt_one B (i _ (sub_mem H.sA (algebraMap_mem_expansionRing h.le))) (by
    rintro x ⟨d, d0, d1, z, ⟨m, n⟩, q⟩ e
    have u : C d = C 0 + (X - C c) * z.2 := by
      have := (H.fn _ (sub_mem (h0_cG d) (mul_mem (H.lin c) m))).1 (by
        show _ - _ * RingHom.fst _ _ z = 0
        rw [q, mul_left_comm, mul_comm _ x, e, mul_one, sub_self])
      rw [map_zero, zero_add]
      exact sub_eq_zero.1 this
    have u' : C d = C d + (X - C c) * 0 := by simp
    have k := h0_sum (g := z.2) n h (u ▸ h0_C d1)
    rw [← u, u'] at k
    exact d0 ((h0_sum (zero_mem _) h (u' ▸ h0_C d1)).unique k))
  refine ⟨V, ⟨fun e => ((valuation_lt_one_iff_eq_zero_or_inv_notMem V _).1 b).elim (H.l0 h) fun o => o (e ▸ ValuationSubring.mem_top _), fun x o => ?_⟩, fun x m => a x (i x m), b⟩
  obtain ⟨x, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
  obtain ⟨d, d0, d1, d2⟩ := h0_d (p := p) ‖x‖
  exact a _ ⟨d, d0, d1, by rw [← map_mul]; exact algebraMap_mem_expansionRing (by rwa [norm_mul])⟩
theorem unV {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ h0A Γ, a ∈ V) {c : Qb p} (h : ‖c‖ < 1) (hc : V.valuation (s - algebraMap _ F c) < 1) : IsParameterAt L V (s - algebraMap _ F c) := by
  have k : ∀ l : Multiset (Qb p), ∃ n : ℕ, V.valuation (h0P s l) = V.valuation (s - algebraMap _ F c) ^ n := fun l => by
    induction l using Multiset.induction_on with
    | empty => exact ⟨0, by simp [h0_zero]⟩
    | cons d l k =>
      obtain ⟨n, k⟩ := k
      rw [h0_cons, map_mul, k]
      rcases ((V.valuation_le_one_iff _).2 (sub_mem (hV _ H.sA) (algebraMap_mem_of_Pl pl d))).eq_or_lt with o | o
      · exact ⟨n, by rw [o, one_mul]⟩
      · exact ⟨n + 1, by rw [value_unique_of_Pl pl o hc, pow_succ']⟩
  refine ⟨H.mem _ (H.lin c), hc, fun a m o => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨d, l, l', u, u1, u2, u3, d1, -, -, e⟩ := H.str m a0
  obtain ⟨n, q⟩ := k l
  obtain ⟨n', q'⟩ := k l'
  replace e := congrArg V.valuation e
  rw [map_mul, map_mul, map_mul, q, q', valuation_algebraMap_eq_one_of_Pl pl (norm_pos_iff.1 (d1 ▸ v.pos a0)), valuation_eq_one_of_inv_mem₅ (hV _ u1) (hV _ u2) fun e => by simp [e] at u3, one_mul, mul_one] at e
  exact (le_of_mul_pow_eq_pow_of_lt_one ((_root_.map_ne_zero _).2 (H.l0 h)) hc e).2 o
theorem reg {a} (m : a ∈ L) (o : v a ≤ 1) (h : ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ h0A Γ, a ∈ V) → ∀ c : Qb p, ‖c‖ < 1 → V.valuation (s - algebraMap _ F c) < 1 → a ∈ V) : a ∈ h0A Γ := by
  by_cases a0 : a = 0
  · exact a0 ▸ zero_mem _
  obtain ⟨d, l, l', u, u1, -, -, d1, k, k', e⟩ := H.str m a0
  have q := e ▸ mul_mem (mul_mem (algebraMap_mem_expansionRing (d1 ▸ o)) (H.pA l k)) u1
  clear e
  induction l' using Multiset.induction_on with
  | empty => rwa [h0_zero, mul_one] at q
  | cons c l' ih =>
    have c1 := k' c (Multiset.mem_cons_self _ _)
    have k2 := fun c m => k' c (Multiset.mem_cons_of_mem m)
    obtain ⟨z, ⟨z1, z2⟩, e⟩ := q
    obtain ⟨b, -, g, g1, w⟩ := H.div z1 z2 c1
    obtain ⟨V, pl, hV, hc⟩ := H.exV c1
    replace e : z.1 = (s - algebraMap _ F c) * (a * h0P s l') := by rw [mul_left_comm, ← h0_cons]; exact e
    obtain rfl : b = 0 := value_unique_of_Pl pl (w ▸ valuation_mul_lt_one_of_lt_one_of_mem hc (hV g g1)) (by rw [map_zero, sub_zero, e]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (mul_mem (h V pl hV c c1 hc) (hV _ (H.pA l' k2))))
    rw [map_zero, sub_zero, e] at w
    exact ih k2 (mul_left_cancel₀ (H.l0 c1) w ▸ g1)
theorem phi : ∃ φ : h0A Γ →+* (Qb p)⟦X⟧, ∀ a, (a.1, φ a) ∈ Γ ∧ φ a ∈ h0R p ∧ ∀ f, (a.1, f) ∈ Γ → φ a = f := by
  have u : ∀ a f g, (a, f) ∈ Γ → (a, g) ∈ Γ → f = g := fun a f g m n => sub_eq_zero.1 ((H.fn _ (sub_mem m n)).1 (sub_self a))
  have : ∀ a : h0A Γ, ∃ f, (a.1, f) ∈ Γ ∧ f ∈ h0R p := by
    rintro ⟨_, z, m, rfl⟩
    exact ⟨z.2, m⟩
  choose φ a b using this
  exact ⟨⟨⟨⟨φ, u _ _ _ (a 1) (one_mem Γ)⟩, fun x y => u _ _ _ (a _) (mul_mem (a x) (a y))⟩, u _ _ _ (a 0) (zero_mem Γ), fun x y => u _ _ _ (a _) (add_mem (a x) (a y))⟩,
    fun x => ⟨a x, b x, fun f => u _ _ _ (a x)⟩⟩
theorem exP : ∃ W : ValuationSubring F, IsSpecialFibrePoint₂ p v W ∧ IsParameterAt L W s ∧ (∀ a ∈ h0A Γ, a ∈ W) ∧ (∀ a, v a < 1 → W.valuation a < 1) ∧ ∀ a ∈ L, a ∈ W → ∃ b ∈ h0A Γ, v (a - b) < 1 := by
  obtain ⟨W, w1, w2, w3⟩ := H.exW
  have si := ((valuation_lt_one_iff_eq_zero_or_inv_notMem W s).1 w3).resolve_left H.s0
  have w4 : ∀ a ∈ W, v a ≤ 1 := fun a m => not_lt.1 fun o => si (by
    have := mul_mem (w2 (s⁻¹ * a⁻¹) (by simpa [H.vs] using inv_lt_one_of_one_lt₀ o)) m
    rwa [inv_mul_cancel_right₀ (v.pos_iff.1 (one_pos.trans o))] at this)
  have w5 : ∀ a, v a < 1 → W.valuation a ≤ W.valuation s := fun a o => by
    rw [← div_mul_cancel₀ a H.s0, map_mul]
    exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (w2 _ (by simpa [H.vs] using o)))
  have w6 : ∀ a ∈ L, a ∈ W → v a = 1 → (W.valuation a < 1 → W.valuation a ≤ W.valuation s) ∧ ∃ b ∈ h0A Γ, v (a - b) < 1 := fun a m o a1 => by
    obtain ⟨n, n', w, u, u1, u2, u3, q, e⟩ := H.stw m a1
    have e' := congrArg W.valuation e
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, valuation_eq_one_of_inv_mem₅ (w1 _ u1) (w1 _ u2) fun e => by simp [e] at u3,
      W.valuation.map_eq_of_sub_lt (x := 1) (y := w) (by rw [map_one]; exact (w5 _ q).trans_lt w3), map_one, mul_one, mul_one] at e'
    have k := le_of_mul_pow_eq_pow_of_lt_one ((_root_.map_ne_zero _).2 H.s0) w3 e'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (k.1 ((W.valuation_le_one_iff _).2 o))
    refine ⟨k.2, _, mul_mem (pow_mem H.sA j) u1, ?_⟩
    rw [show a = s ^ j * u * w from mul_right_cancel₀ (pow_ne_zero n' H.s0) (by rw [e]; ring), ← mul_sub_one]
    simpa [H.vs, u3] using q
  refine ⟨W, ⟨w4, w2, fun c o => w1 _ (algebraMap_mem_expansionRing o), s⁻¹, by simp [H.vs], si⟩, ⟨(H.aL H.sA).1, w3, fun a m o => ?_⟩, w1, fun a o => (w5 a o).trans_lt w3, fun a m o => ?_⟩
  · have k := (W.valuation_le_one_iff _).1 o.le
    exact (w4 a k).eq_or_lt.elim (fun e => (w6 a m k e).1 o) (w5 a)
  · exact (w4 a o).eq_or_lt.elim (fun e => (w6 a m o e).2) fun e => ⟨0, zero_mem _, by rwa [sub_zero]⟩
theorem sz {W V : ValuationSubring F} (w1 : ∀ a ∈ h0A Γ, a ∈ W) (w3 : W.valuation s < 1) (w5 : ∀ a, v a < 1 → W.valuation a < 1) (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ h0A Γ, a ∈ V) {c : Qb p} (c1 : ‖c‖ < 1)
    (hc : V.valuation (s - algebraMap _ F c) < 1) : T.L.PlaceLiesInLocalDisc p ⟨W, h0A Γ⟩ V := by
  refine ⟨pl, fun a ⟨z, ⟨z1, z2⟩, e⟩ => ?_⟩
  obtain rfl : z.1 = a := e
  obtain ⟨b, -, g, g1, w⟩ := H.div z1 z2 c1
  refine ⟨b, by rw [w]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (hV g g1), fun o => not_le.1 fun b1 => ?_⟩
  have k : W.valuation (z.1 - algebraMap _ F b) < 1 := by
    rw [w]
    exact valuation_mul_lt_one_of_lt_one_of_mem (W.valuation.map_sub_lt w3 (w5 _ (by rwa [H.vc]))) (w1 g g1)
  have := W.valuation.map_sub_lt o k
  rw [sub_sub_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, _root_.map_eq_zero] at this
  exact this.elim (norm_pos_iff.1 (one_pos.trans_le b1)) fun k => k (w1 _ (algebraMap_mem_expansionRing (by rw [norm_inv]; exact inv_le_one_of_one_le₀ b1)))
theorem dk (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) (d0 : D s ≠ 0) : ∃ W, IsDiscParameter₂ v D L ⟨W, h0A Γ⟩ s := by
  obtain ⟨W, pt, un, w1, w5, w6⟩ := H.exP
  have w3 := un.2.1
  have zs : ∀ V, T.L.PlaceLiesInLocalDisc p ⟨W, h0A Γ⟩ V → ∀ a ∈ h0A Γ, a ∈ V := fun V h a m => let ⟨_, o, _⟩ := h.2 a m; mem_of_valuation_sub_algebraMap_lt_one h.1 o
  obtain ⟨φ, f⟩ := H.phi
  refine ⟨W, pt, un, fun a => ⟨fun m => ⟨(H.aL m).1, (H.aL m).2, fun V h => zs V h a m⟩,
    fun h => H.reg h.1 h.2.1 fun V pl hV c c1 hc => h.2.2 V (H.sz w1 w3 w5 pl hV c1 hc)⟩, w1, fun a m => ⟨?_, w6 a m⟩, H.sA, φ, (f _).2.2 _ H.sx, fun a => ?_, fun c c1 => ?_, fun V c h hc => ?_⟩
  · obtain ⟨y, y1, z, z1, y2, z2, y0, e⟩ := H.cov a m
    exact ⟨_, fst_mem_expansionRing y1 y2, y0, by rw [e]; exact fst_mem_expansionRing z1 z2⟩
  · have k1 := H.isGreatest_norm_coeff_of_mem_graph (f a).1 (f a).2.1
    have k2 := H.der al d0 (f a).1
    dsimp only at k1 k2
    exact ⟨fun c e => (f a).2.2 _ (by rw [e]; exact h0_cG c), k1, h0_adj (f a).2.1, ⟨D a / D s, fst_mem_expansionRing k2 (h0_der (f a).2.1)⟩, div_mul_cancel₀ _ d0, (f _).2.2 _ k2⟩
  · obtain ⟨V, pl, hV, hc⟩ := H.exV c1
    exact ⟨V, H.sz w1 w3 w5 pl hV c1 hc, hc⟩
  · obtain ⟨d, o, c1⟩ := h.2 s H.sA
    obtain rfl := value_unique_of_Pl h.1 o hc
    refine ⟨H.unV h.1 (zs V h) (c1 w3) hc, fun a => ?_⟩
    obtain ⟨b, k, g, g1, w⟩ := H.div (f a).1 (f a).2.1 (c1 w3)
    dsimp only at k w
    exact ⟨b, k, by rw [w]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (zs V h g g1), by rwa [w, mul_div_cancel_left₀ _ (H.l0 (c1 w3))]⟩
end h0G
theorem h0_main : ForAllExpansionData fun _ _ _ _ _ v D L s => (∀ W, IsDiscParameter₂ v D L W s → HasIsometricExpansion v L W.A s) ∧ ∀ A, HasIsometricExpansion v L A s → ∃ W, IsDiscParameter₂ v D L W s ∧ ∀ a ∈ A, v a ≤ 1 → a ∈ W.A := fun p _ F _ _ v D L _ na vc s al d0 => by
  refine ⟨fun W ⟨_, _, a, _, b, h, φ, c, d, _⟩ => ⟨fun x m => ((a x).1 m).1, fun x o => (a _).2 ⟨L.algebraMap_mem x, (vc x).trans_le o, fun V k => algebraMap_mem_of_Pl k.1 x⟩, fun x m => (b x m).1,
    h, φ, c, fun x => ⟨(d x).1, (d x).2.1, (d x).2.2.1⟩⟩, fun A h => ?_⟩
  obtain ⟨Γ, H, k⟩ := h0_gam na vc h
  obtain ⟨W, w⟩ := H.dk al d0
  exact ⟨_, w, k⟩
theorem h0_of : H0' := h0_main
end ProPGrothendieck.CurveTowers.T.B
