import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem valuation_lt_one_of_inv_not_mem {F : Type} [Field F] (V : ValuationSubring F) {a : F} (n : a⁻¹ ∉ V) : V.valuation a < 1 :=
  lt_of_not_ge fun q => n ((V.valuation_le_one_iff _).1 ((map_inv₀ V.valuation _).trans_le (inv_le_one_of_one_le₀ q)))
theorem inv_not_mem_of_valuation_lt_one {F : Type} [Field F] (V : ValuationSubring F) {a : F} (a0 : a ≠ 0) (l : V.valuation a < 1) : a⁻¹ ∉ V := fun m => by
  have := (V.valuation_le_one_iff _).2 m
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero V.valuation).2 a0))] at this
  exact this.not_gt l
theorem exists_mul_pow_mem_discRing_sub_one_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F}
    (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {W : ResidueDisc₂ F} {y : F} {n : ℕ} (n0 : n ≠ 0) (dk : IsDiscParameter₂ v D L W s) (y0 : y ≠ 0) (my : y ^ n ∈ L)
    (ur : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∃ g ∈ L, V.valuation (y * g) = 1) : ∃ g ∈ L, (g * y) ^ n ∈ W.A ∧ W.valuation ((g * y) ^ n - 1) < 1 := by
  have ac := CurveTowers.T.B.h1_c vc dk
  obtain ⟨pt, un, hA, aW, fr, ms, φ, φs, h1, h2, h3⟩ := dk
  have aL : ∀ {a}, a ∈ W.A → a ∈ L := fun m => ((hA _).1 m).1
  have sat : ∀ {a}, a ∈ W.A → ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ W.A := fun m c o => (hA _).2 ⟨L.smul_mem (aL m), o, fun V h => by
    rw [Algebra.smul_def]; exact mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c) (((hA _).1 m).2.2 V h)⟩
  have v1 : ∀ (f : W.A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW _ f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have vs : v s = 1 := v1 ⟨s, ms⟩ 1 (by simp [φs])
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 := fun {c} l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vs, vc] using l)).trans vs
  have pl : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∃ c t, t = s - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ IsParameterAt L V t ∧ ∀ a ∈ W.A, V.valuation a < 1 → a / t ∈ W.A := fun V sz => by
    obtain ⟨c, c1, c2⟩ := sz.2 s ms
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨c, _, rfl, c2 un.2.1, k1, fun a m l => ?_⟩
    obtain ⟨b, -, b1, b2⟩ := k2 ⟨a, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
    simpa using b2
  have ind : ∀ P : F → Prop, (∀ f ∈ W.A, v f = 1 → (∀ c : Qb p, ‖c‖ < 1 → ∀ k, ∀ f' ∈ W.A, f = (s - algebraMap _ _ c) ^ (k + 1) * f' → P f') → P f) → ∀ f ∈ W.A, v f = 1 → P f := fun P h f m o => by
    have dv : ∀ (c : W.A), (∃ d, ‖d‖ < 1 ∧ c.1 = algebraMap (Qb p) _ d) → ∀ (f : W.A) k n, 1 ≤ ‖PowerSeries.coeff n (φ ((⟨s, ms⟩ - c) ^ k * f))‖ → ∃ m, m + k = n ∧ 1 ≤ ‖PowerSeries.coeff m (φ f)‖ := fun c ⟨d, l, e⟩ f k => by
      induction k with
      | zero => exact fun n h => ⟨n, rfl, by simpa using h⟩
      | succ k ih =>
        intro n h
        rw [pow_succ', mul_assoc, map_mul, map_sub, φs, (h1 c).1 d e, sub_mul, map_sub, PowerSeries.coeff_C_mul] at h
        have u : ‖d * PowerSeries.coeff n (φ ((⟨s, ms⟩ - c) ^ k * f))‖ < 1 := by
          rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (((h1 _).2.1.2 ⟨n, rfl⟩).trans (pt.1 _ (aW _ (Subtype.prop _))))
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
    obtain ⟨j, rfl, hj⟩ := dv ⟨_, ac c l.le⟩ ⟨c, l, rfl⟩ ⟨f', m'⟩ (k + 1) n (by subst e; exact hn)
    exact ih j (by omega) f' m' hj
  have st : ∀ f ∈ W.A, v f = 1 → W.W.valuation f = 1 ∨ ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation f < 1 := fun f m o => ((W.W.valuation_le_one_iff _).2 (aW _ m)).eq_or_lt.imp_right fun l => by
    by_contra! H
    exact inv_not_mem_of_valuation_lt_one _ (v.ne_zero_iff.1 (o ▸ one_ne_zero)) l (aW _ ((hA _).2 ⟨inv_mem (aL m), by rw [map_inv₀, o, inv_one], fun V h =>
      not_not.1 fun n => (H V h).not_gt (valuation_lt_one_of_inv_not_mem _ n)⟩))
  have sc : ∀ b ∈ W.A, b ≠ 0 → ∃ c : Qb p, v (c ^ n • b) = 1 := fun b m o => by
    obtain ⟨i, hi⟩ := (h1 ⟨b, m⟩).2.1.1
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff i (φ ⟨b, m⟩))⁻¹ (Nat.pos_of_ne_zero n0)
    exact ⟨c, by rw [abv_smul_eq_norm_mul vc, e, norm_inv, show ‖_‖ = v b from hi, inv_mul_cancel₀ (v.ne_zero o)]⟩
  have sa : ∀ {a}, a ∈ W.A → ∀ {c : Qb p}, v (c • a) = 1 → c • a ∈ W.A := fun m _ o => sat m _ o.le
  obtain ⟨b, b1, b0, b2⟩ := (fr _ my).1
  have mf : (b * y) ^ n ∈ W.A := by
    rw [mul_pow, ← pow_sub_one_mul n0 b, mul_assoc, mul_comm b]; exact mul_mem (pow_mem b1 _) b2
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  obtain ⟨g, mg, mu, u1⟩ := ind (fun f => ∀ g ∈ L, (y * g) ^ n = f → ∃ g ∈ L, (y * g) ^ n ∈ W.A ∧ W.W.valuation ((y * g) ^ n) = 1) (fun f m o ih g mg e => by
    obtain l | ⟨V, sz, l⟩ := st f m o
    · exact ⟨g, mg, e ▸ m, e ▸ l⟩
    obtain ⟨c, t, ht, c1, k1, k2⟩ := pl V sz
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, t1 c1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    obtain ⟨h, mh, eh⟩ := ur V sz
    have h0 : h ≠ 0 := by rintro rfl; simp at eh
    have e2 : V.valuation (y * g) = V.valuation (g / h) := by
      rw [← one_mul (V.valuation (g / h)), ← eh, ← map_mul, mul_assoc, mul_div_cancel₀ _ h0]
    have y1 := e2.trans_le (k1.2.2 _ (div_mem mg mh) (by rwa [← e, map_pow, pow_lt_one_iff n0, e2] at l))
    have : ∀ k ≤ n, f / t ^ k ∈ W.A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ← e, map_pow]
        exact (pow_le_pow_left' y1 n).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    exact ih c c1 (n - 1) _ (this n le_rfl) (by rw [← ht, Nat.sub_add_cancel (Nat.pos_of_ne_zero n0), mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (g / t) (div_mem mg k1.1) (by rw [← mul_div_assoc, div_pow, e]))
    _ (sa mf e) e (c • b) (L.smul_mem (aL b1)) (by rw [mul_smul_comm, smul_pow, mul_comm])
  obtain ⟨V, sz, l⟩ := h2 0 (by simp)
  obtain ⟨d, -, -, d2⟩ := (h3 V 0 sz l).2 ⟨_, mu⟩
  simp only [map_zero, sub_zero] at d2
  have l1 : W.W.valuation ((y * g) ^ n - algebraMap _ _ d) < 1 := by
    have := mul_lt_one_of_nonneg_of_lt_one_right ((W.W.valuation_le_one_iff _).2 (aW _ d2)) zero_le un.2.1
    rwa [← map_mul, div_mul_cancel₀ _ (v.ne_zero_iff.1 (vs ▸ one_ne_zero))] at this
  have d3 : W.W.valuation (algebraMap _ _ d) = 1 := (W.W.valuation.map_eq_of_sub_lt (by rw [u1, Valuation.map_sub_swap]; exact l1)).trans u1
  have d4 : ‖d‖ = 1 := (vc d).symm.trans (a0_v1 pt d3)
  have d0 : d ≠ 0 := norm_ne_zero_iff.1 (d4 ▸ one_ne_zero)
  obtain ⟨r, er⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ (Nat.pos_of_ne_zero n0)
  have e1 : (r • g * y) ^ n = d⁻¹ • (y * g) ^ n := by rw [smul_mul_assoc, smul_pow, er, mul_comm]
  refine ⟨r • g, L.smul_mem mg, e1 ▸ sat mu _ (by rw [abv_smul_eq_norm_mul vc, norm_inv, d4, inv_one, one_mul]; exact pt.1 _ (aW _ mu)), ?_⟩
  have e2 : d⁻¹ • (y * g) ^ n - 1 = algebraMap _ _ d⁻¹ * ((y * g) ^ n - algebraMap _ _ d) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ d0, map_one, Algebra.smul_def]
  rw [e1, e2, map_mul, map_inv₀ (algebraMap (Qb p) F), map_inv₀, d3, inv_one, one_mul]
  exact l1
theorem discDivisorsPrincipal_of (km : Z.TowerLayersStatement) : DiscDivisorsPrincipal := fun p _ X U _ W _ _ _ dk y y0 n n0 my => exists_mul_pow_mem_discRing_sub_one_lt_one X.gd.1 X.gd.2.1 n0 dk y0 my fun V sz => by
  obtain ⟨u, mu, e⟩ := (km p X U _ rfl).2.2.2.2.2.2.1 V sz.1 y
  have u0 : V.valuation u ≠ 0 := e ▸ (map_ne_zero V.valuation).2 y0
  exact ⟨u⁻¹, inv_mem mu, by rw [map_mul, map_inv₀, e, mul_inv_cancel₀ u0]⟩
theorem discDivisorsPrincipal_holds : DiscDivisorsPrincipal := discDivisorsPrincipal_of Z.towerLayersStatement_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
