import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {s : F} {ζ : Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (z : IsPrimitiveRoot ζ p)
include na vc z in
theorem h1_nf {W : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) (sm : IsSmoothWithCoordinate v D L s) {A : Subring F} (aL : ∀ {a}, a ∈ A → a ∈ L) (aW : ∀ {a}, a ∈ A → a ∈ W) (sat : ∀ {a}, a ∈ A → ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ A)
    (iv : ∀ {a}, a ∈ A → W.valuation a = 1 → a⁻¹ ∈ A) (pa : ∀ g ∈ L, v g = 1 → ∃ a ∈ A, ∀ c : Qb p, c • (g - a) ∈ W → v (c • (g - a)) < 1)
    {u g G : F} (mu : u ∈ A) (u1 : W.valuation u = 1) (mg : g ∈ L) (G1 : v G ≤ 1) (e : u = g ^ p * (1 + (ζ - 1) ^ p • G)) :
    ∃ a ∈ L, a ≠ 0 ∧ ∃ G ∈ A, u * a ^ p = 1 + (ζ - 1) ^ p • G := by
  have pp : p.Prime := Fact.out
  obtain ⟨p0, l⟩ := norm_sub_one_pos_and_lt_one z
  have bin := @a0_bin _ _ _ _ _ _ _ na vc z
  generalize ζ - 1 = η at *
  have h0 := norm_pos_iff.1 p0
  have G2 : v (η ^ p • G) ≤ ‖η‖ ^ p := by rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
  have G3 : W.valuation (1 + η ^ p • G) = 1 := W.valuation.map_one_add_of_lt (a0_lt pt (G2.trans_lt (pow_lt_one₀ (norm_nonneg _) l pp.ne_zero)))
  have g2 : W.valuation g = 1 := by rwa [e, map_mul, G3, mul_one, map_pow, pow_eq_one_iff_of_nonneg zero_le pp.ne_zero] at u1
  have g1 := a0_v1 pt g2
  obtain ⟨a, ma, a1, a2⟩ : ∃ a ∈ A, W.valuation a = 1 ∧ v (g - a) ≤ ‖η‖ := by
    obtain ⟨a, ma, k⟩ := pa g mg g1
    have q1 : v (g - a) < 1 := by simpa using k 1 (by simpa using sub_mem ((W.valuation_le_one_iff _).1 g2.le) (aW ma))
    refine ⟨a, ma, (W.valuation.map_eq_of_sub_lt (by rw [g2, Valuation.map_sub_swap]; exact a0_lt pt q1)).trans g2, not_lt.1 fun q2 => ?_⟩
    obtain ⟨N, ϖ, -, n1, -, n2⟩ := sm.2.1 {⟨g - a, sub_mem mg (aL ma)⟩}
    have q0 := (norm_nonneg _).trans_lt q2
    obtain ⟨n, hn⟩ := (n2 _ (n1 _ (Finset.mem_singleton_self _))).1 (v.pos_iff.1 q0)
    rw [← norm_zpow] at hn
    generalize ϖ ^ n = c at hn
    dsimp only at hn
    rw [hn] at q0 q1 q2
    have c0 := norm_pos_iff.1 q0
    have e1 : v (c⁻¹ • (g - a)) = 1 := by rw [abv_smul_eq_norm_mul vc, hn, norm_inv, inv_mul_cancel₀ q0.ne']
    obtain ⟨r, k1, k2⟩ := bin q2.le q1.le (pt.1 a (aW ma)) e1.le
    rw [smul_inv_smul₀ c0, add_sub_cancel] at k1
    replace k2 : v r < 1 := (mul_lt_iff_lt_one_left q0).1 (k2.trans_lt q2)
    have k3 : v ((c ^ p)⁻¹ • (g ^ p * η ^ p • G)) < 1 := by
      rw [abv_smul_eq_norm_mul vc, map_mul, map_pow, g1, one_pow, one_mul, norm_inv, norm_pow, inv_mul_lt_one₀ (pow_pos q0 _)]
      exact G2.trans_lt (pow_lt_pow_left₀ q2 (norm_nonneg _) pp.ne_zero)
    have k4 : (c ^ p)⁻¹ • (u - a ^ p) = (c⁻¹ • (g - a)) ^ p + (r + (c ^ p)⁻¹ • (g ^ p * η ^ p • G)) := by
      rw [e, mul_add, mul_one, add_sub_right_comm, smul_add, sub_eq_iff_eq_add'.2 k1, inv_smul_smul₀ (pow_ne_zero _ c0), add_assoc]
    have k5 := abv_add_lt_of_lt_of_lt na k2 k3
    have := aW (sat (sub_mem mu (pow_mem ma p)) (c ^ p)⁻¹ (k4 ▸ abv_add_le_of_le_of_le na (by rw [map_pow, e1, one_pow]) k5.le))
    rw [k4, add_mem_cancel_right (pt.2.1 _ k5), ← W.valuation_le_one_iff, map_pow, pow_le_one_iff pp.ne_zero, W.valuation_le_one_iff] at this
    exact (k _ this).ne e1
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have a3 := a0_v1 pt a1
  have e1 : v (η⁻¹ • (g / a - 1)) ≤ 1 := by rwa [abv_smul_eq_norm_mul vc, div_sub_one a0, map_div₀, a3, div_one, norm_inv, inv_mul_le_one₀ p0]
  obtain ⟨r, k1, k2⟩ := bin le_rfl l.le v.map_one.le e1
  rw [smul_inv_smul₀ h0, add_sub_cancel, one_pow] at k1
  generalize η⁻¹ • (g / a - 1) = ε at *
  have q1 : v (g / a) = 1 := by rw [map_div₀, g1, a3, div_one]
  have k3 : u * a⁻¹ ^ p = 1 + η ^ p • (ε ^ p + r + (g / a) ^ p * G) := by
    rw [smul_add, ← add_assoc, ← k1, e, ← mul_smul_comm]; ring
  have k4 : v (ε ^ p + r + (g / a) ^ p * G) ≤ 1 := (integralElementsSubring₂ na).add_mem (add_mem (pow_mem e1 _) ((mul_le_iff_le_one_left p0).1 k2)) (mul_mem (pow_mem q1.le _) G1)
  have k5 := sat (sub_mem (mul_mem mu (pow_mem (iv ma a1) p)) (one_mem _)) (η ^ p)⁻¹
  rw [k3, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ h0)] at k5
  exact ⟨a⁻¹, inv_mem (aL ma), inv_ne_zero a0, _, k5 k4, k3⟩
include vc in
theorem h1_c {W : ResidueDisc₂ F} (dk : IsDiscParameter₂ v D L W s) (c : Qb p) (l : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A :=
  (dk.2.2.1 _).2 ⟨L.algebraMap_mem c, (vc c).trans_le l, fun _ h => SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c⟩
include na vc z in
theorem h1_a {W : ResidueDisc₂ F} {G y : F} (sm : IsSmoothWithCoordinate v D L s) (dk : IsDiscParameter₂ v D L W s) (mG : G ∈ L) (G1 : v G ≤ 1) (ey : y ^ p = 1 + (ζ - 1) ^ p • G)
    (ur : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∃ g ∈ L, V.valuation (y * g) = 1) : ∃ g ∈ L, g ≠ 0 ∧ ∃ G ∈ W.A, (y * g) ^ p = 1 + (ζ - 1) ^ p • G := by
  have pp : p.Prime := Fact.out
  have ac := h1_c vc dk
  obtain ⟨pt, un, hA, aW, fr, ms, φ, φs, h1, -, h3⟩ := dk
  have my : y ^ p ∈ L := ey ▸ add_mem (one_mem L) (L.smul_mem mG)
  have y0 : y ≠ 0 := by
    rintro rfl
    have : v ((ζ - 1) ^ p • G) < 1 := by
      rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) (norm_sub_one_pos_and_lt_one z).2 pp.ne_zero) G1
    rw [zero_pow pp.ne_zero, eq_comm, add_eq_zero_iff_neg_eq] at ey
    simp [← ey] at this
  have aL : ∀ {a}, a ∈ W.A → a ∈ L := fun m => ((hA _).1 m).1
  have sat : ∀ {a}, a ∈ W.A → ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ W.A := fun m c o => (hA _).2 ⟨L.smul_mem (aL m), o, fun V h => by
    rw [Algebra.smul_def]; exact mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c) (((hA _).1 m).2.2 V h)⟩
  have v1 : ∀ (f : W.A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW _ f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 ∧ W.W.valuation (s - algebraMap _ _ c) < 1 := fun {c} l =>
    have e : v s = 1 := v1 ⟨s, ms⟩ 1 (by simp [φs])
    ⟨(abv_eq_of_abv_sub_lt₂ na (by simpa [e, vc] using l)).trans e, W.W.valuation.map_sub_lt un.2.1 (a0_lt pt (vc c ▸ l))⟩
  have pl : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → ∃ c t, t = s - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ IsParameterAt L V t ∧ (∀ a ∈ W.A, ∃ b, (a - algebraMap (Qb p) _ b) / t ∈ W.A) ∧
      ∀ a ∈ W.A, V.valuation a < 1 → a / t ∈ W.A := fun V sz => by
    obtain ⟨c, c1, c2⟩ := sz.2 s ms
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨c, _, rfl, c2 un.2.1, k1, fun a m => (k2 ⟨a, m⟩).imp fun _ h => h.2.2, fun a m l => ?_⟩
    obtain ⟨b, -, b1, b2⟩ := k2 ⟨a, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
    simpa using b2
  have iv : ∀ {a}, a ∈ W.A → W.W.valuation a = 1 → a⁻¹ ∈ W.A := fun {a} m o => (hA _).2 ⟨inv_mem (aL m), by rw [map_inv₀, a0_v1 pt o, inv_one], fun V sz => by
    by_contra n
    obtain ⟨c, t, rfl, c1, -, -, k⟩ := pl V sz
    obtain ⟨u1, u2⟩ := t1 c1
    have := mul_lt_one_of_nonneg_of_lt_one_right ((W.W.valuation_le_one_iff _).2 (aW _ (k a m ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr n))))) zero_le u2
    rw [← map_mul, div_mul_cancel₀ _ (v.ne_zero_iff.1 (u1 ▸ one_ne_zero))] at this
    exact this.ne o⟩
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
    exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim (v.ne_zero_iff.1 (o ▸ one_ne_zero)) (· (aW _ ((hA _).2 ⟨inv_mem (aL m), by rw [map_inv₀, o, inv_one], fun V h =>
      not_not.1 fun n => (H V h).not_gt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr n))⟩)))
  have sc : ∀ b ∈ W.A, b ≠ 0 → ∃ c : Qb p, v (c ^ p • b) = 1 := fun b m o => by
    obtain ⟨n, hn⟩ := (h1 ⟨b, m⟩).2.1.1
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff n (φ ⟨b, m⟩))⁻¹ pp.pos
    exact ⟨c, by rw [abv_smul_eq_norm_mul vc, e, norm_inv, show ‖_‖ = v b from hn, inv_mul_cancel₀ (v.ne_zero o)]⟩
  have sa : ∀ {a}, a ∈ W.A → ∀ {c : Qb p}, v (c • a) = 1 → c • a ∈ W.A := fun m _ o => sat m _ o.le
  have pa : ∀ g ∈ L, v g = 1 → ∃ a ∈ W.A, ∀ c : Qb p, c • (g - a) ∈ W.W → v (c • (g - a)) < 1 := fun g m o => by
    obtain ⟨b, b1, b0, b2⟩ := (fr g m).1
    rw [mul_comm] at b2
    obtain ⟨c, e⟩ := sc b b1 b0
    refine ind (fun b => ∀ g, b * g ∈ W.A → ∃ a ∈ W.A, ∀ c : Qb p, c • (g - a) ∈ W.W → v (c • (g - a)) < 1) (fun b m o ih g mg => ?_) _ (sa b1 e) e g
      (by rw [smul_mul_assoc]; exact sa b2 (by rw [← smul_mul_assoc, map_mul, e, o, one_mul]))
    obtain l | ⟨V, sz, l⟩ := st b m o
    · exact ⟨g, by simpa [v.ne_zero_iff.1 (o ▸ one_ne_zero)] using mul_mem (iv m l) mg, by simp⟩
    obtain ⟨c, t, rfl, c1, -, k1, k2⟩ := pl V sz
    obtain ⟨u1, u2⟩ := t1 c1
    have t0 := v.ne_zero_iff.1 (u1 ▸ one_ne_zero)
    obtain ⟨a, ma, h⟩ := ih c c1 0 _ (k2 b m l) (by rw [zero_add, pow_one, mul_div_cancel₀ _ t0]) ((s - algebraMap _ _ c) * g) (by rwa [← mul_assoc, div_mul_cancel₀ _ t0])
    obtain ⟨d, md⟩ := k1 a ma
    exact ⟨_, md, (show (algebraMap _ _ d + ((s - algebraMap _ _ c) * g - a)) / (s - algebraMap _ _ c) = g - (a - algebraMap _ _ d) / (s - algebraMap _ _ c) by field_simp; ring) ▸ abv_smul_principalPart_lt_one pt na vc u1 u2 h d⟩
  obtain ⟨b, b1, b0, b2⟩ := (fr _ my).1
  have mf : (b * y) ^ p ∈ W.A := by
    rw [mul_pow, ← pow_sub_one_mul pp.ne_zero b, mul_assoc, mul_comm b]; exact mul_mem (pow_mem b1 _) b2
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  obtain ⟨g, mg, mu, u1⟩ := ind (fun f => ∀ g ∈ L, (y * g) ^ p = f → ∃ g ∈ L, (y * g) ^ p ∈ W.A ∧ W.W.valuation ((y * g) ^ p) = 1) (fun f m o ih g mg e => by
    obtain l | ⟨V, sz, l⟩ := st f m o
    · exact ⟨g, mg, e ▸ m, e ▸ l⟩
    obtain ⟨c, t, ht, c1, k1, -, k2⟩ := pl V sz
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1).1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    obtain ⟨h, mh, eh⟩ := ur V sz
    have h0 : h ≠ 0 := by rintro rfl; simp at eh
    have e2 : V.valuation (y * g) = V.valuation (g / h) := by
      rw [← one_mul (V.valuation (g / h)), ← eh, ← map_mul, mul_assoc, mul_div_cancel₀ _ h0]
    have y1 := e2.trans_le (k1.2.2 _ (div_mem mg mh) (by rwa [← e, map_pow, pow_lt_one_iff pp.ne_zero, e2] at l))
    have : ∀ k ≤ p, f / t ^ k ∈ W.A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ← e, map_pow]
        exact (pow_le_pow_left' y1 p).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    exact ih c c1 (p - 1) _ (this p le_rfl) (by rw [← ht, Nat.sub_add_cancel pp.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (g / t) (div_mem mg k1.1) (by rw [← mul_div_assoc, div_pow, e]))
    _ (sa mf e) e (c • b) (L.smul_mem (aL b1)) (by rw [mul_smul_comm, smul_pow, mul_comm])
  obtain ⟨a, ma, a0, H, mH, k⟩ := h1_nf na vc z pt sm aL (aW _) sat iv pa mu u1 mg G1 (by rw [mul_pow, ey, mul_comm])
  exact ⟨g * a, mul_mem mg ma, mul_ne_zero (by rintro rfl; simp [pp.ne_zero] at u1) a0, H, mH, by rw [← k, ← mul_assoc, mul_pow]⟩
end ProPGrothendieck.CurveTowers.T.B
