import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem b0_of (ds : OrdinaryDiscs) : B0 := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx O gd y W V₀ s₁ d md my pt us sz kv mv one
  have pp : p.Prime := Fact.out
  obtain ⟨A, s, φ, hA, un, φs, h1, -, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx O gd).2 W pt
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af O) x W := Set.ext_iff.1 hA _
  have al := k0_alg T mx (k0_tr T (dx ▸ one_ne_zero))
  have y0 : y ≠ 0 := by rintro rfl; simp at mv
  replace one : ∀ V', PlaceLiesInResidueDisc (fx _ T.af O) x W V' → (∀ a ∈ fx (Qb p) T.af O, a ∈ V' ↔ a ∈ V₀) ∨ ∃ a ∈ fx (Qb p) T.af O, V'.valuation y = V'.valuation a := fun V' h => (one V' h).imp_right (exists_valuation_eq_of_unramified_root T O V' my)
  have fL : ∀ a ∈ fx (Qb p) T.af O, T.af d a = a := fun a m => (tower_mem_fixedField_iff T _ a).1 m d md
  generalize fx (Qb p) T.af O.toSubgroup = L at *
  have aW : ∀ {a}, a ∈ A → a ∈ W := fun m => a0_W pt (hA.1 m)
  have v1 : ∀ (f : A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 ∧ W.valuation (s - algebraMap _ _ c) < 1 ∧ s.1 - algebraMap _ _ c ∈ A := fun {c} l =>
    have e := v1 s 1 (by simp [φs])
    ⟨(abv_eq_of_abv_sub_lt₂ na (by simpa [e, vc] using l)).trans e, W.valuation.map_sub_lt un.2.1 (a0_lt pt (vc c ▸ l)), sub_mem s.2 (hA.2 (a0_c l.le))⟩
  have ind : ∀ P : T.KK → Prop, (∀ f ∈ A, v f = 1 → (∀ c : Qb p, ‖c‖ < 1 → ∀ k, ∀ f' ∈ A, f = (s - algebraMap _ _ c) ^ (k + 1) * f' → P f') → P f) → ∀ f ∈ A, v f = 1 → P f := fun P h f m o => by
    have dv : ∀ (c : A), (∃ d, ‖d‖ < 1 ∧ c.1 = algebraMap (Qb p) _ d) → ∀ (f : A) k n, 1 ≤ ‖PowerSeries.coeff n (φ ((s - c) ^ k * f))‖ → ∃ m, m + k = n ∧ 1 ≤ ‖PowerSeries.coeff m (φ f)‖ := fun c ⟨d, l, e⟩ f k => by
      induction k with
      | zero => exact fun n h => ⟨n, rfl, by simpa using h⟩
      | succ k ih =>
        intro n h
        rw [pow_succ', mul_assoc, map_mul, map_sub, φs, (h1 c).1 d e, sub_mul, map_sub, PowerSeries.coeff_C_mul] at h
        have u : ‖d * PowerSeries.coeff n (φ ((s - c) ^ k * f))‖ < 1 := by
          rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (((h1 _).2.1.2 ⟨n, rfl⟩).trans (pt.1 _ (aW (Subtype.prop _))))
        replace h := (le_max_iff.1 ((h.trans_eq (congrArg _ (sub_eq_add_neg _ _))).trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right (by rw [norm_neg]; exact u.not_ge)
        cases n with
        | zero => norm_num at h
        | succ n =>
          obtain ⟨m, rfl, h'⟩ := ih n (by rwa [PowerSeries.coeff_succ_X_mul] at h)
          exact ⟨m, rfl, h'⟩
    obtain ⟨n, hn⟩ := (h1 ⟨f, m⟩).2.1.1
    replace hn := (hn.trans o).ge
    clear o
    induction n using Nat.strong_induction_on generalizing f with | _ n ih =>
    refine h f m (v1 _ n hn) fun c l k f' m' e => ?_
    obtain ⟨j, rfl, hj⟩ := dv ⟨_, hA.2 (a0_c l.le)⟩ ⟨c, l, rfl⟩ ⟨f', m'⟩ (k + 1) n (by subst e; exact hn)
    exact ih j (by omega) f' m' hj
  have st : ∀ f ∈ A, v f = 1 → W.valuation f = 1 ∨ ∃ V c t, t = s.1 - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ PlaceLiesInResidueDisc L x W V ∧ V.valuation f < 1 ∧ IsParameterAt L V t ∧ 
      ∀ a ∈ A, V.valuation a < 1 → a / t ∈ A := fun f m o => ((W.valuation_le_one_iff _).2 (aW m)).eq_or_lt.imp_right fun l => by
    obtain ⟨V, sz, l⟩ := exists_valuation_lt_one_zero_in_disc pt gd hA m o l
    obtain ⟨c, c1, c2⟩ := sz.2 s (hA.1 s.2)
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨V, c, _, rfl, c2 un.2.1, sz, l, k1, fun a m l => ?_⟩
    obtain ⟨b, -, b1, b2⟩ := k2 ⟨a, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
    simpa using b2
  have sc : ∀ b ∈ A, b ≠ 0 → ∃ c : Qb p, v (c ^ p • b) = 1 := fun b m o => by
    obtain ⟨n, hn⟩ := (h1 ⟨b, m⟩).2.1.1
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff n (φ ⟨b, m⟩))⁻¹ pp.pos
    exact ⟨c, by rw [abv_smul_eq_norm_mul vc, e, norm_inv, show ‖_‖ = v b from hn, inv_mul_cancel₀ (v.ne_zero o)]⟩
  have sa : ∀ {a}, a ∈ A → ∀ {c : Qb p}, v (c • a) = 1 → c • a ∈ A := fun m _ o => hA.2 (a0_sat pt gd (hA.1 m) o.le)
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 my (al.1 _)
  have mf : (b * y) ^ p ∈ A := by
    rw [mul_pow, ← pow_sub_one_mul pp.ne_zero b, mul_assoc]; exact mul_mem (pow_mem (hA.2 b1) _) (hA.2 b2)
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  have c0 : c • b ≠ 0 := smul_ne_zero (by rintro rfl; simp [pp.ne_zero] at e) b0
  obtain ⟨c₀, c1, c2⟩ := sz.2 s (hA.1 s.2)
  replace c2 := c2 un.2.1
  obtain ⟨r1, r2, r3⟩ := t1 c2
  obtain ⟨r, hr⟩ : ∃ r, r = s.1 - algebraMap (Qb p) _ c₀ := ⟨_, rfl⟩
  have dr : D r = D s := by simp [hr]
  rw [← hr] at r1 r2 r3
  have r0 : r ≠ 0 := by rintro rfl; simp at r1
  obtain ⟨h, mh, h0, u, mu, j, u1, k⟩ := ind (fun f => ∀ h ∈ L, h ≠ 0 → ∀ j, (h * y) ^ p = f * r ^ j → ∃ h ∈ L, h ≠ 0 ∧ ∃ u ∈ A, ∃ j, W.valuation u = 1 ∧ (h * y) ^ p = u * r ^ j) (fun f m o ih h mh h0 j e => by
    obtain l | ⟨V, c, t, ht, c1', pl, l, k1, k2⟩ := st f m o
    · exact ⟨h, mh, h0, f, m, j, l, e⟩
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1').1]; exact one_ne_zero)
    by_cases q : c = c₀
    · obtain rfl : t = r := by rw [ht, hr, q]
      exact ih c c1' 0 _ (k2 f m l) (by rw [← ht, zero_add, pow_one, mul_div_cancel₀ _ t0]) h mh h0 (j + 1) (by rw [e, pow_succ', ← mul_assoc, div_mul_cancel₀ _ t0])
    obtain ⟨a, ma, ea⟩ := (one V pl).resolve_left fun o => q (SurfaceActionLimitTower.A.place_residue_unique sz.1 (ht ▸ (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 k1.2.1).imp_right (mt (o _ (inv_mem k1.1)).2)) :) c1)
    have rv : V.valuation r = 1 := ((V.valuation_le_one_iff _).2 (SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ pl.1 (pl.2 r (hA.1 r3)).choose_spec.1)).eq_of_not_lt fun o => q (SurfaceActionLimitTower.A.place_residue_unique pl.1 (ht ▸ k1.2.1 :) (hr ▸ o :))
    have ef : V.valuation f = V.valuation (h * a) ^ p := by rw [map_mul, ← ea, ← map_mul, ← map_pow, e, map_mul, map_pow, rv, one_pow, mul_one]
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := k1.2.2 _ (mul_mem mh ma) (by rwa [ef, pow_lt_one_iff pp.ne_zero] at l)
    have : ∀ k ≤ p, f / t ^ k ∈ A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ef]
        exact (pow_le_pow_left' y1 p).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    exact ih c c1' (p - 1) _ (this p le_rfl) (by rw [← ht, Nat.sub_add_cancel pp.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (h / t) (div_mem mh k1.1) (div_ne_zero h0 t0) j
      (by rw [div_mul_eq_mul_div, div_pow, e, div_mul_eq_mul_div])) _ (sa mf e) e _ (L.smul_mem (a0_L b1)) c0 0 (by rw [smul_mul_assoc, smul_pow, pow_zero, mul_one])
  have u0 : u ≠ 0 := by rintro rfl; simp at u1
  have w1 : ∀ (V : ValuationSubring T.KK) {a}, a ≠ 0 → a ∈ V → a⁻¹ ∈ V → V.valuation a = 1 := fun V a o m m' =>
    ((V.valuation_le_one_iff _).2 m).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim o (· m')
  have rL := a0_L (hA.1 r3)
  have nj : ¬ p ∣ j := by
    rintro ⟨j, rfl⟩
    have e : (h * y / r ^ j) ^ p = u := by rw [div_pow, k, pow_mul', mul_div_cancel_right₀ _ (by positivity)]
    have := inertia_fixes_root_of_unit₅ T (x := x) sz.1 kv (w := h * y / r ^ j) (e ▸ fL u (a0_L (hA.1 mu)) :)
      (e ▸ w1 V₀ u0 (SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ sz.1 (sz.2 u (hA.1 mu)).choose_spec.1) (SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ sz.1 (sz.2 _ (a0_inv (hA.1 mu) u1)).choose_spec.1) :)
    rw [map_div₀, map_mul, map_pow, fL h mh, fL r rL, div_left_inj' (pow_ne_zero _ r0)] at this
    exact mv (mul_left_cancel₀ h0 this)
  have vx : v x = 1 := le_antisymm gd.1.1.2.1 (by simpa [pp.ne_zero] using gd.1.1.2.2 0 (zero_mem _))
  have vs : 1 ≤ v (D s) := by
    obtain ⟨z, m, e⟩ : ∃ z ∈ W, z = x ∨ z = x⁻¹ := (W.mem_or_inv_mem x).elim (fun m => ⟨_, m, .inl rfl⟩) fun m => ⟨_, m, .inr rfl⟩
    obtain ⟨a, ea, -⟩ := (h1 ⟨z, hA.2 (a0_lr m e ⟨e.elim (· ▸ gd.1.1.1) (· ▸ inv_mem gd.1.1.1), isIntegral_algebraMap (A := T.KK) (x := (⟨_, Subring.subset_closure (.inl rfl)⟩ : Subring.closure _))⟩)⟩).2.2.2
    have : v (D z) = 1 := by rcases e with rfl | rfl <;> simp [D.leibniz_inv, dx, vx]
    rw [← show _ = D z from ea, map_mul] at this
    exact this.ge.trans (mul_le_of_le_one_left (v.nonneg _) (pt.1 _ (aW a.2)))
  have s0 : D s ≠ 0 := v.pos_iff.1 (one_pos.trans_le vs)
  have dv : ∀ a ∈ L, v (D a / D s) ≤ v a := fun a m => by
    rw [map_div₀]
    exact (div_le_self (v.nonneg _) vs).trans (by simpa [dx] using (gd.1.2.2.2.2 a m).2)
  have dW : ∀ a ∈ L, W.valuation a = 1 → W.valuation (D a / a * (r / D s)) < 1 := fun a m o => by
    obtain ⟨b, mb, l⟩ := gd.2.2 W pt a m ((W.valuation_le_one_iff _).1 o.le)
    obtain ⟨b', e, -⟩ := (h1 ⟨b, hA.2 mb⟩).2.2.2
    have := add_mem (pt.2.1 _ ((dv _ (sub_mem m (a0_L mb))).trans_lt l)) (aW b'.2)
    rw [eq_div_of_mul_eq s0 e, ← add_div, map_sub, sub_add_cancel, ← W.valuation_le_one_iff] at this
    rw [show D a / a * (r / D s) = D a / D s * r / a by ring, map_div₀, o, div_one, map_mul]
    exact (mul_le_of_le_one_left' this).trans_lt r2
  have e1 : W.valuation (p * D y / y * (r / D s)) = 1 := by
    have E := congrArg (fun z => D z / z) k
    simp only [b0_pow D (mul_ne_zero h0 y0), b0_mul D h0 y0, b0_mul D u0 (pow_ne_zero _ r0), b0_pow D r0, dr] at E
    have nm : ‖(j : Qb p)‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff, pp.coprime_iff_not_dvd]; exact nj
    have wj : W.valuation (algebraMap (Qb p) _ j) = 1 := w1 W ((map_ne_zero _).2 (norm_ne_zero_iff.1 (nm ▸ one_ne_zero))) (pt.2.2.1 _ nm.le) (map_inv₀ (algebraMap (Qb p) T.KK) _ ▸ pt.2.2.1 _ (by simp [nm]))
    rw [map_natCast] at wj
    have vp : v p < 1 := by rw [← map_natCast (algebraMap (Qb p) _), vc]; exact AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
    refine (W.valuation.map_eq_of_sub_lt ?_).trans wj
    rw [wj, show p * D y / y * (r / D s) - j = D u / u * (r / D s) - p * (D h / D s / h) * r by
      rw [mul_div_assoc, eq_sub_of_add_eq' ((mul_add _ _ _).symm.trans E)]; field_simp; ring]
    refine W.valuation.map_sub_lt (dW u (a0_L (hA.1 mu)) u1) (a0_lt pt ?_)
    rw [map_mul, map_mul, r1, mul_one, map_div₀]
    exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) vp (div_le_one_of_le₀ (dv h mh) (v.nonneg _))
  have wr : W.valuation r ≠ 0 := (map_ne_zero _).2 r0
  have e2 : W.valuation (s₁ / r) = 1 := by
    have : W.valuation (s / r) = 1 := by
      rw [show s / r = 1 + algebraMap (Qb p) _ c₀ / r by rw [one_add_div r0, hr, sub_add_cancel]]
      exact W.valuation.map_one_add_of_lt (a0_lt pt (by rwa [map_div₀, r1, div_one, vc]))
    rw [map_div₀, div_eq_one_iff_eq wr] at this ⊢
    exact le_antisymm ((un.2.2 _ us.1 us.2.1).trans this.le) (us.2.2 _ rL r2)
  have q0 : s₁ / r ≠ 0 := fun o => by simp [o] at e2
  have e3 := W.valuation.map_one_add_of_lt (dW _ (div_mem us.1 rL) e2)
  have E := b0_mul D q0 r0
  rw [div_mul_cancel₀ _ r0, dr] at E
  rw [show 1 + D (s₁ / r) / (s₁ / r) * (r / D s) = D s₁ / s₁ * (r / D s) by rw [E, add_mul, add_comm]; congr 1; field_simp] at e3
  rw [show p * D y / y / D s₁ * s₁ = p * D y / y * (r / D s) / (D s₁ / s₁ * (r / D s)) by rw [mul_div_mul_right _ _ (div_ne_zero r0 s0), div_div_eq_mul_div, div_mul_eq_mul_div], map_div₀, e1, e3, div_one]
end ProPGrothendieck.CurveTowers.A.P
