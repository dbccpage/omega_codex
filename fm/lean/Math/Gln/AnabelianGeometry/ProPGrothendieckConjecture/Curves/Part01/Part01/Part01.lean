import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem a0_of (ds : P.OrdinaryDiscs) : P.A0 := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx O gd ζ y W z y0 my pt hu
  have s0 := s0_holds
  have pp : p.Prime := Fact.out
  obtain ⟨A, s, φ, hA, un, φs, h1, -, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx O gd).2 W pt
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af O) x W := Set.ext_iff.1 hA _
  have ht : Transcendental (Qb p) x := fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    simp at dx
  have al := k0_alg T mx ht
  have ur : ∀ V t, PlaceLiesInResidueDisc (fx _ T.af O) x W V → IsParameterAt (fx _ T.af O) V t → ∀ g ∈ fx (Qb p) T.af O, V.valuation (g * y) < 1 → V.valuation (g * y) ≤ V.valuation t := fun V t sz h g mg =>
    valuation_le_of_fixed_by_inertia T O sz.1 h fun V' a b d o k => by rw [map_mul, (tower_mem_fixedField_iff T _ g).1 mg d o, hu V' (b_sz sz (fun _ => a0_L) a b) d o k]
  clear hu
  have nd := kummerNormalForm_of s0 p _ v D _ Y.odd na vc x ζ gd.1 z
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
  have st : ∀ f ∈ A, v f = 1 → W.valuation f = 1 ∨ ∃ V c t, t = s.1 - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ PlaceLiesInResidueDisc L x W V ∧ V.valuation f < 1 ∧ IsParameterAt L V t ∧ (∀ a ∈ A, ∃ b, (a - algebraMap (Qb p) _ b) / t ∈ A) ∧
      ∀ a ∈ A, V.valuation a < 1 → a / t ∈ A := fun f m o => ((W.valuation_le_one_iff _).2 (aW m)).eq_or_lt.imp_right fun l => by
    obtain ⟨V, sz, l⟩ := exists_valuation_lt_one_zero_in_disc pt gd hA m o l
    obtain ⟨c, c1, c2⟩ := sz.2 s (hA.1 s.2)
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨V, c, _, rfl, c2 un.2.1, sz, l, k1, fun a m => (k2 ⟨a, m⟩).imp fun _ h => h.2.2, fun a m l => ?_⟩
    obtain ⟨b, -, b1, b2⟩ := k2 ⟨a, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
    simpa using b2
  have sc : ∀ b ∈ A, b ≠ 0 → ∃ c : Qb p, v (c ^ p • b) = 1 := fun b m o => by
    obtain ⟨n, hn⟩ := (h1 ⟨b, m⟩).2.1.1
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff n (φ ⟨b, m⟩))⁻¹ pp.pos
    exact ⟨c, by rw [abv_smul_eq_norm_mul vc, e, norm_inv, show ‖_‖ = v b from hn, inv_mul_cancel₀ (v.ne_zero o)]⟩
  have sa : ∀ {a}, a ∈ A → ∀ {c : Qb p}, v (c • a) = 1 → c • a ∈ A := fun m _ o => hA.2 (a0_sat pt gd (hA.1 m) o.le)
  have pa : ∀ g ∈ L, v g = 1 → ∃ a ∈ A, ∀ c : Qb p, c • (g - a) ∈ W → v (c • (g - a)) < 1 := fun g m o => by
    obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 m (al.1 g)
    obtain ⟨c, e⟩ := sc b (hA.2 b1) b0
    refine ind (fun b => ∀ g, b * g ∈ A → ∃ a ∈ A, ∀ c : Qb p, c • (g - a) ∈ W → v (c • (g - a)) < 1) (fun b m o ih g mg => ?_) _ (sa (hA.2 b1) e) e g
      (by rw [smul_mul_assoc]; exact sa (hA.2 b2) (by rw [← smul_mul_assoc, map_mul, e, o, one_mul]))
    obtain l | ⟨V, c, t, rfl, c1, -, l, -, k1, k2⟩ := st b m o
    · exact ⟨g, by simpa [v.ne_zero_iff.1 (o ▸ one_ne_zero)] using mul_mem (hA.2 (a0_inv (hA.1 m) l)) mg, by simp⟩
    obtain ⟨u1, u2, -⟩ := t1 c1
    have t0 := v.ne_zero_iff.1 (u1 ▸ one_ne_zero)
    obtain ⟨a, ma, h⟩ := ih c c1 0 _ (k2 b m l) (by rw [zero_add, pow_one, mul_div_cancel₀ _ t0]) ((s - algebraMap _ _ c) * g) (by rwa [← mul_assoc, div_mul_cancel₀ _ t0])
    obtain ⟨d, md⟩ := k1 a ma
    exact ⟨_, md, (show (algebraMap _ _ d + ((s - algebraMap _ _ c) * g - a)) / (s - algebraMap _ _ c) = g - (a - algebraMap _ _ d) / (s - algebraMap _ _ c) by field_simp; ring) ▸ abv_smul_principalPart_lt_one pt na vc u1 u2 h d⟩
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 my (al.1 _)
  have mf : (b * y) ^ p ∈ A := by
    rw [mul_pow, ← pow_sub_one_mul pp.ne_zero b, mul_assoc]; exact mul_mem (pow_mem (hA.2 b1) _) (hA.2 b2)
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  have c0 : c • b ≠ 0 := smul_ne_zero (by rintro rfl; simp [pp.ne_zero] at e) b0
  obtain ⟨g, mg, u, mu, u1, k⟩ := ind (fun f => ∀ q ∈ L, (q * y) ^ p = f → ∃ g ∈ L, ∃ u ∈ A, W.valuation u = 1 ∧ f = g ^ p * u) (fun f m o ih q mq e => by
    obtain l | ⟨V, c, t, ht, c1, pl, l, k1, -, k2⟩ := st f m o
    · exact ⟨1, one_mem _, f, m, l, by simp⟩
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1).1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := ur V t pl k1 q mq (by rwa [← e, map_pow, pow_lt_one_iff pp.ne_zero] at l)
    have : ∀ k ≤ p, f / t ^ k ∈ A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ← e, map_pow]
        exact (pow_le_pow_left' y1 p).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    obtain ⟨g, mg, u, mu, u1, k⟩ := ih c c1 (p - 1) _ (this p le_rfl) (by rw [← ht, Nat.sub_add_cancel pp.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (q / t) (div_mem mq k1.1) (by rw [div_mul_eq_mul_div, div_pow, e])
    exact ⟨t * g, mul_mem k1.1 mg, u, mu, u1, by rw [mul_pow, mul_assoc, ← k, mul_div_cancel₀ _ (pow_ne_zero _ t0)]⟩) _ (sa mf e) e (c • b) (L.smul_mem (a0_L b1)) (by rw [smul_mul_assoc, smul_pow])
  obtain ⟨h, mh, G, mG, η, k', o⟩ := a0_nf na vc z Y.odd pt gd hA pa mu u1 (nd u (a0_L (hA.1 mu)) (by rintro rfl; simp at u1))
  refine ⟨g * h / c • b, div_mem (mul_mem mg mh) (L.smul_mem (a0_L b1)), G, mG, η, ?_, o⟩
  rw [div_pow, div_mul_eq_mul_div, mul_pow, mul_assoc, ← k', ← k, ← smul_pow, ← smul_mul_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ c0)]
end ProPGrothendieck.CurveTowers.A.P
