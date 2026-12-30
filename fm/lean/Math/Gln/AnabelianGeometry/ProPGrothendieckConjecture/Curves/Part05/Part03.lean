import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ}
theorem a1_key (na : IsNonarchimedean v) {ω n m g G G' : F} (z : IsPrimitiveRoot ω p) (h : v (ω - 1) < v n) (k : v m ≤ v n) (g1 : v g ≤ 1) (G1 : v G ≤ 1) (G2 : v G' ≤ 1)
    (e : 1 + n ^ p * G = g ^ p * (1 + m ^ p * G')) : v ((g - 1) / n) ≤ 1 ∧ v (G - ((g - 1) / n) ^ p - (m / n * g) ^ p * G') < 1 := by
  have n0 : 0 < v n := (v.nonneg _).trans_lt h
  have n1 : n ≠ 0 := v.pos_iff.1 n0
  have b := st_bin (p := p) na v.map_one.le (abv_sub_le_of_le_of_le na g1 v.map_one.le)
  rw [add_sub_cancel, one_pow] at b
  have q : ∀ r, v n ≤ r → v (g - 1) ≤ r → v (g ^ p - (1 + (g - 1) ^ p)) < r ^ p := fun r x y => by
    refine (b.trans (mul_le_mul (abv_primitiveRoot_eq_one_and_abv_prime_le na z).2 y (v.nonneg _) (pow_nonneg (v.nonneg _) _))).trans_lt ?_
    rw [← pow_sub_one_mul hp.out.ne_zero r]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h.trans_le x) (v.nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)) (n0.trans_le x)
  have a : v (g - 1) ≤ v n := not_lt.1 fun l => by
    have u : v (G * n ^ p - g ^ p * (G' * m ^ p)) ≤ v n ^ p := abv_sub_le_of_le_of_le na (st_mul G1 (v.map_pow _ _).le)
      (st_mul (st_p1 g1 p) (st_mul G2 ((v.map_pow _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) k p))))
    have w := abv_sub_lt_of_lt_of_lt na (u.trans_lt (pow_lt_pow_left₀ l n0.le hp.out.ne_zero)) (q _ l.le le_rfl)
    rw [show G * n ^ p - g ^ p * (G' * m ^ p) - (g ^ p - (1 + (g - 1) ^ p)) = (g - 1) ^ p by linear_combination e, v.map_pow] at w
    exact w.false
  refine ⟨by rwa [map_div₀, div_le_one n0], ?_⟩
  rw [show G - ((g - 1) / n) ^ p - (m / n * g) ^ p * G' = (g ^ p - (1 + (g - 1) ^ p)) / n ^ p by
    rw [mul_pow, div_pow, div_pow, eq_div_iff (pow_ne_zero p n1)]; field_simp; linear_combination e, map_div₀, v.map_pow, div_lt_one (pow_pos n0 p)]
  exact q _ le_rfl a
theorem a1_fix {W : ValuationSubring F} {ω w r : F} (z : IsPrimitiveRoot ω p) (τ : F ≃+* F) (k : PreservesValuationSubring₃ τ W) (t1 : τ ω = ω) (t2 : τ r = r) (t3 : τ (w ^ p) = w ^ p) (u : W.valuation (w ^ p) = 1)
    (h : W.valuation ((w ^ p - r ^ p) / (ω - 1) ^ p) < 1) : τ w = w := by
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  have o : ω - 1 ≠ 0 := sub_ne_zero.2 (z.ne_one hp.out.one_lt)
  have r1 : ∀ a : F, W.valuation (a ^ p) = 1 → W.valuation a = 1 := fun a x => (pow_eq_one_iff_of_nonneg zero_le p0).1 (by rwa [← map_pow])
  have w1 := r1 w u
  have w0 : w ≠ 0 := fun x => by simp [x] at w1
  obtain ⟨j, l⟩ : ∃ j, W.valuation ((w - ω ^ j * r) / (ω - 1)) < 1 := by
    by_contra! H
    have e := congrArg (eval w) (X_pow_sub_C_eq_prod z hp.out.pos (rfl : r ^ p = r ^ p))
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at e
    refine h.not_ge ((Finset.one_le_prod' fun i (_ : i ∈ Finset.range p) => H i).trans_eq ?_)
    rw [← map_prod, Finset.prod_div_distrib, e, Finset.prod_const, Finset.card_range]
  have l' : W.valuation (τ ((w - ω ^ j * r) / (ω - 1))) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at l ⊢
    rwa [← map_inv₀, k, map_eq_zero_iff _ τ.injective]
  have s := W.valuation.map_sub_lt l' l
  by_contra c
  have y : IsPrimitiveRoot (τ w / w) p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (by rw [div_pow, ← map_pow, t3, div_self (pow_ne_zero p w0)]) fun x => c (div_eq_one_iff_eq w0 |>.1 x))
  obtain ⟨i, -, x⟩ := y.eq_pow_of_pow_eq_one z.pow_eq_one
  have g : W.valuation (∑ j ∈ Finset.range i, (τ w / w) ^ j) ≤ 1 := (W.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem ((W.valuation_le_one_iff _).1 (r1 _ (by rw [y.pow_eq_one, map_one])).le) _)
  have f := geom_sum_mul (τ w / w) i
  have := mul_lt_one_of_nonneg_of_lt_one_right g zero_le s
  rw [← map_mul, map_div₀, map_sub, map_mul τ, map_pow, map_sub, t1, t2, map_one, ← sub_div, sub_sub_sub_cancel_right, show τ w - w = (τ w / w - 1) * w by field_simp,
    ← mul_div_assoc, ← mul_assoc, f, x, mul_div_cancel_left₀ _ o] at this
  exact this.ne w1
variable [Algebra (Qb p) F] {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ValuationSubring F} {a x : F}
theorem a1_small (P : IsSpecialFibrePoint₂ p v W) (h : v a < 1) : W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, or_iff_not_imp_left]
  exact fun o k => (P.1 _ k).not_gt (by rwa [map_inv₀, one_lt_inv₀ (v.pos o)])
theorem a1_unit (P : IsSpecialFibrePoint₂ p v W) (h : W.valuation a = 1) : v a = 1 :=
  (P.1 a ((W.valuation_le_one_iff a).1 h.le)).eq_of_not_lt fun l => (a1_small P l).ne h
theorem mem_of_mem_modelChart (P : IsSpecialFibrePoint₂ p v W) (k : x ∈ W) (h : a ∈ ModelChart L x) : a ∈ W := by
  obtain ⟨-, R, m, e⟩ := h
  have l : Subring.closure (insert x (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) ≤ W.toSubring :=
    Subring.closure_le.2 (Set.insert_subset k fun _ ⟨c, u, w⟩ => w ▸ P.2.2.1 c u)
  have i : IsIntegral W a := ⟨R.map (Subring.inclusion l), m.map _, (eval₂_map _ _ _).trans e⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
  exact y.2
theorem a1_lr (P : IsSpecialFibrePoint₂ p v W) (h : a ∈ ModelLocalRing L x W) : a ∈ L ∧ a ∈ W := by
  obtain ⟨y, k, -, b, m, u, n⟩ := h
  have o : b ≠ 0 := fun e => by simp [e] at u
  refine ⟨mul_div_cancel_right₀ a o ▸ div_mem n.1 m.1, (W.valuation_le_one_iff a).1 ?_⟩
  simpa [u] using (W.valuation_le_one_iff _).2 (mem_of_mem_modelChart P k n)
theorem a1_par (P : IsSpecialFibrePoint₂ p v W) (g : Gd v D L x) (d : D x = 1) {s t : F} (u : IsParameterAt L W s) (u' : IsParameterAt L W t) (t0 : t ≠ 0) (t1 : v (D t) = 1)
    (h : ∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a) : W.valuation (D s / D t) = 1 := by
  have e : W.valuation (s / t) = 1 := by
    rw [map_div₀, le_antisymm (u'.2.2 s u.1 u.2.1) (u.2.2 t u'.1 u'.2.1), div_self (by simpa using t0)]
  have m := div_mem u.1 u'.1
  obtain ⟨b, k, l⟩ := g.2.2 W P _ m ((W.valuation_le_one_iff _).1 e.le)
  obtain ⟨c, n, f⟩ := h b k
  have o : D t ≠ 0 := fun o => by simp [o] at t1
  have r := (g.1.2.2.2.2 _ (sub_mem m (a1_lr P k).1)).2
  rw [d, v.map_one, mul_one] at r
  have w : D (s / t - b) / D t ∈ W := P.2.1 _ (by rw [map_div₀, t1, div_one]; exact r.trans_lt l)
  have i : D s = s / t * D t + t * D (s / t) := by
    conv_lhs => rw [← div_mul_cancel₀ s t0, D.leibniz]
    rfl
  rw [show D s / D t = s / t + t * (c + D (s / t - b) / D t) by rw [i, map_sub, ← f]; field_simp; ring, W.valuation.map_add_eq_of_lt_left, e]
  rw [e, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le u'.2.1 ((W.valuation_le_one_iff _).2 (add_mem n w))
theorem a1_le (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ η μ : Qb p} {g G G' : F} (z : IsPrimitiveRoot ζ p) (h : ‖ζ - 1‖ < ‖η‖) (m : g ∈ L) (g1 : v g ≤ 1)
    (r : ResidueNotPthPower v L G) (G2 : v G' ≤ 1) (e : 1 + η ^ p • G = g ^ p * (1 + μ ^ p • G')) : ‖η‖ ≤ ‖μ‖ := not_lt.1 fun l => by
  simp only [Algebra.smul_def, map_pow] at e
  have k := (a1_key na (z.map_of_injective (algebraMap _ F).injective) (by rwa [← map_one (algebraMap (Qb p) F), ← map_sub, vc, vc]) (by rw [vc, vc]; exact l.le) g1 r.2.1 G2 e).2
  have u : v (G' * (g * (algebraMap _ F μ / algebraMap _ F η)) ^ p) < 1 := (st_mul G2 (v.map_pow _ _).le).trans_lt (pow_lt_one₀ (v.nonneg _) ((st_mul g1 le_rfl).trans_lt (by
    rwa [map_div₀, vc, vc, div_lt_one ((norm_nonneg _).trans_lt l)])) hp.out.ne_zero)
  refine (r.2.2 _ (div_mem (sub_mem m (one_mem L)) (L.algebraMap_mem η))).not_gt ((congrArg v ?_).trans_lt (st_lt na k u))
  ring
theorem a1_of (s0 : S0) (ds : ResidueDiscLemma) (a0 : A0) : A1 := by
  intro p hp Y T v D x fu na vc xm dx O gd ζ η G y z m G1 e
  have p0 := hp.out.ne_zero
  have ds' := (ds p Y T v D x fu na vc xm dx O gd).2
  have fix := tower_mem_fixedField_iff T O.toSubgroup
  have a0' := a0 p Y T v D x fu na vc xm dx O gd ζ y
  generalize fx (Qb p) T.af O.toSubgroup = L at *
  have z' := z.map_of_injective (algebraMap _ T.KK).injective
  have zc : algebraMap _ T.KK ζ - 1 = algebraMap _ _ (ζ - 1) := by rw [map_sub, map_one]
  have ym : y ^ p ∈ L := e ▸ add_mem (one_mem L) (L.smul_mem m)
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  have vs : ‖η‖ < 1 → v (y ^ p) = 1 := fun l => by
    rw [e, abv_eq_of_abv_sub_lt₂ na (b := 1), v.map_one]
    rw [add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow, v.map_one]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) l p0) G1
  have N : v (y ^ p) = 1 → ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G' ∈ ModelLocalRing L x W, ∃ μ : Qb p, y ^ p = g ^ p * (1 + μ ^ p • G') ∧ W.valuation (1 + μ ^ p • G') = 1 ∧ v g = 1 ∧
      (μ = ζ - 1 ∨ ‖ζ - 1‖ < ‖μ‖ ∧ ‖μ‖ ≤ ‖η‖ ∧ ResidueNotPthPower v L G') := fun h W P => by
    obtain ⟨g, n, G', n', μ, f, u, o⟩ := a0' W z (fun o => by simp [o, p0] at h) ym P
    rw [f, v.map_mul, a1_unit P u, mul_one, v.map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) p0] at h
    have g0 : g ≠ 0 := fun o => by simp [o] at h
    exact ⟨g, n, G', n', μ, f, u, h, o.imp_right fun o => ⟨o.1, a1_le na vc z o.1 (inv_mem n) (by simp [h]) o.2.2 G1
      (by rw [← e, f, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p g0)]), o.2.2⟩⟩
  refine ⟨fun h h1 r => ⟨div_mem (sm G m).1 ym, fun W s P u => ?_⟩, fun h W P => ?_⟩
  · have η0 : algebraMap _ T.KK η ≠ 0 := by simpa using (norm_nonneg _).trans_lt h
    have y1 : v (y ^ p) = 1 := h1.eq_or_lt.elim (fun l => le_antisymm (e ▸ st_le na v.map_one.le (by rwa [abv_smul_eq_norm_mul vc, norm_pow, l, one_pow, one_mul])) (by
      have := r.2.2 _ (neg_mem (inv_mem (L.algebraMap_mem η)))
      rwa [show G - (-(algebraMap _ T.KK η)⁻¹) ^ p = y ^ p / algebraMap _ _ η ^ p by
        rw [(hp.out.odd_of_ne_two Y.odd).neg_pow, e, Algebra.smul_def, map_pow, inv_pow]; field_simp; ring, map_div₀, v.map_pow (algebraMap _ _ η), vc, l, one_pow, div_one] at this)) vs
    obtain ⟨g, n, G', n', μ, f, w, g1, o⟩ := N y1 W P
    obtain ⟨l1, l2⟩ := a1_lr P n'
    have k := a1_le na vc z h n g1.le r (P.1 _ l2) (e ▸ f)
    obtain ⟨-, k', r'⟩ := o.resolve_left fun o => (o ▸ h).not_ge k
    obtain ⟨A, t, φ, c, u', ft, b, -⟩ := ds' W P
    have b' : ∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a := fun a n => let ⟨a', i, _⟩ := (b ⟨a, c.ge n⟩).2.2.2; ⟨a', (a1_lr P (c.le a'.2)).2, i⟩
    obtain ⟨a, aw, i⟩ := b' G' n'
    have d1 := (((s0 p _ v D L Y.odd na vc x gd.1).2 G' l1).2.1 r'.2.1).1 r'
    have t1 : v (D t) = 1 := le_antisymm ((sm _ u'.1).2.trans (P.1 _ (a1_lr P (c.le t.2)).2)) (by
      rw [dx, v.map_one, ← i] at d1
      exact d1.ge.trans (st_mul (P.1 _ aw) le_rfl))
    have q := a1_par P gd dx u u' (fun o => PowerSeries.X_ne_zero (ft.symm.trans (by rw [show t = 0 from Subtype.ext o, map_zero]))) t1 b'
    have t0 : D t ≠ 0 := fun o => by simp [o] at t1
    rw [← div_div_div_cancel_right₀ t0, ← W.valuation_le_one_iff, map_div₀, q, div_one, W.valuation_le_one_iff]
    have f' := e.symm.trans f
    simp only [Algebra.smul_def, map_pow] at f'
    obtain ⟨j, j'⟩ := a1_key na z' (by rwa [zc, vc, vc]) (by rwa [vc, vc]) g1.le G1 r'.2.1 f'
    have vp : v p < 1 := (abv_primitiveRoot_eq_one_and_abv_prime_le na z').2.trans_lt (pow_lt_one₀ (v.nonneg _) (by rw [zc, vc]; exact h.trans_le h1) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
    have dp : ∀ a ∈ L, v a ≤ 1 → v (D (a ^ p)) < 1 := fun a n l => by
      rw [D.leibniz_pow, nsmul_eq_mul, mul_comm]
      exact (st_mul (st_mul (st_p1 l _) ((sm a n).2.trans l)) le_rfl).trans_lt vp
    have ν : ‖μ / η‖ ≤ 1 := by rwa [norm_div, div_le_one ((norm_nonneg _).trans_lt h)]
    rw [← map_div₀] at j'
    have H := div_mem (sub_mem n (one_mem L)) (L.algebraMap_mem η)
    have K := mul_mem (L.algebraMap_mem (μ / η)) n
    have E := st_lt na (st_lt na ((sm _ (sub_mem (sub_mem m (pow_mem H p)) (mul_mem (pow_mem K p) l1))).2.trans_lt j') (dp _ H j))
      ((st_mul r'.2.1 le_rfl).trans_lt (dp _ K (st_mul ((vc _).trans_le ν) g1.le)))
    rw [map_sub, map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, ← i, show ∀ a b c d : T.KK, a - b - (c + d) + b + d = a - c from fun _ _ _ _ => by ring] at E
    have g0 : g ≠ 0 := fun o => by simp [o] at g1
    have w0 : 1 + μ ^ p • G' ≠ 0 := fun o => by simp [o] at w
    rw [show D G / y ^ p / D t = (D G - (algebraMap _ _ (μ / η) * g) ^ p * (a * D t)) / y ^ p / D t + algebraMap _ _ (μ / η) ^ p * a * (1 + μ ^ p • G')⁻¹ by
      rw [f, mul_pow]; field_simp; ring]
    refine add_mem (P.2.1 _ (by rwa [map_div₀, map_div₀, y1, t1, div_one, div_one])) (mul_mem (mul_mem (pow_mem (P.2.2.1 _ ν) p) aw) ?_)
    rw [← W.valuation_le_one_iff, map_inv₀, w, inv_one]
  · subst h
    obtain ⟨g, n, G', n', μ, f, w, g1, o⟩ := N (vs (norm_sub_one_pos_and_lt_one z).2) W P
    obtain rfl := o.resolve_right fun o => o.1.not_ge o.2.1
    refine ⟨⟨g, n, G', n', f⟩, fun d hd k => ?_⟩
    obtain ⟨A, t, φ, c, u', ft, -, b, b'⟩ := ds' W P
    obtain ⟨V, v1, v2⟩ := b 0 (by simp)
    obtain ⟨β, -, -, i⟩ := (b' V 0 v1 v2).2 ⟨G', c.ge n'⟩
    have t0 : t.1 ≠ 0 := fun o => PowerSeries.X_ne_zero (ft.symm.trans (by rw [show t = 0 from Subtype.ext o, map_zero]))
    have j := mul_lt_one_of_nonneg_of_lt_one_right ((W.valuation_le_one_iff _).2 (a1_lr P (c.le i)).2) zero_le u'.2.1
    rw [← map_mul, map_zero, sub_zero, div_mul_cancel₀ _ t0] at j
    obtain ⟨ρ, l⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (ζ - 1) ^ p * β) hp.out.pos
    have g0 : g ≠ 0 := fun o => by simp [o] at g1
    have f' : (y / g) ^ p = 1 + (ζ - 1) ^ p • G' := by rw [div_pow, f, mul_div_cancel_left₀ _ (pow_ne_zero p g0)]
    have q := a1_fix (w := y / g) (r := algebraMap _ _ ρ) z' (T.af d) k (T.lin.1 d _) (T.lin.1 d _) ((fix _).1 (div_pow y g p ▸ div_mem ym (pow_mem n p)) d hd) (f' ▸ w) (by
      rw [f', ← map_pow, l, zc, Algebra.smul_def, map_add, map_one, map_mul, map_pow, add_sub_add_left_eq_sub, ← mul_sub, mul_div_cancel_left₀ _ (pow_ne_zero p (zc ▸ sub_ne_zero.2 (z'.ne_one hp.out.one_lt)))]
      exact j)
    rwa [map_div₀, (fix _).1 n d hd, div_left_inj' g0] at q
end ProPGrothendieck.CurveTowers.G
