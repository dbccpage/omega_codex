import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.SurfaceActionLimitTower.A AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x f : F} {g : ℕ}
theorem exists_valuation_eq_pow_of_dividesOrders (gn : IsFunctionFieldOfGenus (Qb p) L g) [Algebra.IsIntegral L F] (du : DividesOrders L p f) {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) : ∃ h ∈ L, V.valuation f = V.valuation h ^ p := by
  obtain ⟨_, _, _, -⟩ := gn
  obtain ⟨f0, mf, dd⟩ := du
  let U : Place (Qb p) L := ⟨V.comap (algebraMap L F), fun c => place_algebraMap_mem pl c, fun e => pl.1 (top_unique fun z _ => mem_valuationSubring_of_isIntegral₆ (R := L) (Algebra.IsIntegral.isIntegral z) V fun a => e.ge (ValuationSubring.mem_top a))⟩
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm U
  obtain ⟨m, hm⟩ := dd U
  have h0 : (t ^ m) ^ p ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ ht.1)
  have o : ord U ((⟨f, mf⟩ : L) / (t ^ m) ^ p) = 0 := by
    rw [ord_div U (fun e => f0 (congrArg Subtype.val e)) h0, ord_pow, ord_zpow, ord_unif U ht, hm]; ring
  have a : f / ((t ^ m : L) : F) ^ p ∈ V := (mem_and_valuation_lt_one_iff_of_comap_eq (U := U) rfl _).1.1 ((mem_iff_ord U _).2 o.ge)
  have b : (f / ((t ^ m : L) : F) ^ p)⁻¹ ∈ V := (mem_and_valuation_lt_one_iff_of_comap_eq (U := U) rfl _).1.1 ((mem_iff_ord U ((⟨f, mf⟩ : L) / (t ^ m) ^ p)⁻¹).2 (by rw [ord_inv, o, neg_zero]))
  have h1 : ((t ^ m : L) : F) ^ p ≠ 0 := fun e => h0 (Subtype.ext e)
  rw [← V.valuation_le_one_iff] at a b
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero V.valuation).2 (div_ne_zero f0 h1)))] at b
  have c := le_antisymm a b
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero V.valuation).2 h1), map_pow] at c
  exact ⟨_, (t ^ m).2, c⟩
theorem n1_loc (d0 : D0) (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (gn : IsFunctionFieldOfGenus (Qb p) L g) (ga : IsGalois L F) (dx : D x = 1) (gd : Gd v D L x)
    {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (du : DividesOrders L p f) {W : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) :
    ∃ t, IsParameterAt L W t ∧ t ≠ 0 ∧ v (D t) = 1 ∧ (∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D t = D a) ∧
      ∃ h ∈ L, ∃ G ∈ ModelLocalRing L x W, ∃ η : Qb p, f = h ^ p * (1 + η ^ p • G) ∧ W.valuation (1 + η ^ p • G) = 1 ∧ (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G) := by
  have pp : p.Prime := Fact.out
  obtain ⟨-, ch⟩ := d0_chart p F v D L p2 na vc g x gn ga dx gd
  obtain ⟨y, ey, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H := (ch y ey).2 W pt hy
  obtain ⟨s₀, -, u₀⟩ := H.par
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F := (ch x (.inl rfl)).1.alg
  obtain ⟨A, s, φ, hA, ss, φs, h1, -, -, h3⟩ := (d0 p F v D L p2 na vc g x gn ga dx gd).2 W pt s₀ u₀
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W := Set.ext_iff.1 hA _
  have un : IsParameterAt L W s := ⟨a0_L (hA.1 s.2), by rw [W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt ss (H.un1 u₀))]; exact u₀.2⟩
  have nd := kummerNormalForm_of s0_holds p _ v D _ p2 na vc x ζ gd.1 z
  have aW : ∀ {a}, a ∈ A → a ∈ W := fun m => a0_W pt (hA.1 m)
  have v1 : ∀ (f : A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have vs : v s = 1 := v1 s 1 (by simp [φs])
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 ∧ W.valuation (s - algebraMap _ _ c) < 1 ∧ s.1 - algebraMap _ _ c ∈ A := fun {c} l =>
    ⟨(abv_eq_of_abv_sub_lt₂ na (by simpa [vs, vc] using l)).trans vs, W.valuation.map_sub_lt un.2.1 (a0_lt pt (vc c ▸ l)), sub_mem s.2 (hA.2 (a0_c l.le))⟩
  have ind : ∀ P : F → Prop, (∀ f ∈ A, v f = 1 → (∀ c : Qb p, ‖c‖ < 1 → ∀ k, ∀ f' ∈ A, f = (s - algebraMap _ _ c) ^ (k + 1) * f' → P f') → P f) → ∀ f ∈ A, v f = 1 → P f := fun P h f m o => by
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
  have st : ∀ f ∈ A, v f = 1 → W.valuation f = 1 ∨ ∃ V c t, t = s.1 - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation f < 1 ∧ IsParameterAt L V t ∧ (∀ a ∈ A, ∃ b, (a - algebraMap (Qb p) _ b) / t ∈ A) ∧
      ∀ a ∈ A, V.valuation a < 1 → a / t ∈ A := fun f m o => ((W.valuation_le_one_iff _).2 (aW m)).eq_or_lt.imp_right fun l => by
    obtain ⟨V, sz, l⟩ := exists_valuation_lt_one_zero_in_disc pt gd hA m o l
    obtain ⟨c, c1, c2⟩ := sz.2 s (hA.1 s.2)
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨V, c, _, rfl, c2 un.2.1, sz.1, l, k1, fun a m => (k2 ⟨a, m⟩).imp fun _ h => h.2.2, fun a m l => ?_⟩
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
  have x1 : v x = 1 := by simpa using abv_sub_algebraMap_eq_one na vc gd.1.1 0 (by simp)
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  have dy : v (D y) = 1 := by
    rcases ey with rfl | rfl
    · rw [dx, map_one]
    · rw [Derivation.leibniz_inv, dx, smul_eq_mul, mul_one, v.map_neg, map_pow, map_inv₀, x1, inv_one, one_pow]
  have b' : ∀ a ∈ ModelLocalRing L x W, ∃ b ∈ W, b * D s = D a := fun a n => let ⟨a', i, _⟩ := (h1 ⟨a, hA.2 n⟩).2.2.2; ⟨a', aW a'.2, i⟩
  have ds1 : v (D s.1) = 1 := le_antisymm ((sm _ un.1).2.trans vs.le) (by
    obtain ⟨b, mb, e⟩ := b' y (a0_lr hy ey (mem_dsB_of_mem_integralPolynomialRing (mem_of_eq_or_eq_inv gd.1.1.1 ey) self_mem_integralPolynomialRing))
    rw [← dy, ← e, map_mul]
    exact mul_le_of_le_one_left (v.nonneg _) (pt.1 _ mb))
  refine ⟨s, un, v.ne_zero_iff.1 (vs ▸ one_ne_zero), ds1, b', ?_⟩
  obtain ⟨f0, mf, -⟩ := id du
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 mf (al.1 _)
  have mb : b ^ p * f ∈ A := by
    rw [← pow_sub_one_mul pp.ne_zero b, mul_assoc]; exact mul_mem (pow_mem (hA.2 b1) _) (hA.2 b2)
  obtain ⟨c, e⟩ := sc _ mb (mul_ne_zero (pow_ne_zero _ b0) f0)
  have c0 : c • b ≠ 0 := smul_ne_zero (by rintro rfl; simp [pp.ne_zero] at e) b0
  have : Algebra.IsIntegral L F := ga.to_normal.toIsAlgebraic.isIntegral
  obtain ⟨g, mg, u, mu, u1, k⟩ := ind (fun f => (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ h ∈ L, V.valuation f = V.valuation h ^ p) → ∃ g ∈ L, ∃ u ∈ A, W.valuation u = 1 ∧ f = g ^ p * u) (fun f m o ih K => by
    obtain l | ⟨V, c, t, ht, c1, pl, l, k1, -, k2⟩ := st f m o
    · exact ⟨1, one_mem _, f, m, l, by simp⟩
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1).1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    obtain ⟨h, mh, e⟩ := K V pl
    have y1 := k1.2.2 h mh (by rwa [e, pow_lt_one_iff pp.ne_zero] at l)
    have : ∀ k ≤ p, f / t ^ k ∈ A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), e]
        exact (pow_le_pow_left' y1 p).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    obtain ⟨g, mg, u, mu, u1, k⟩ := ih c c1 (p - 1) _ (this p le_rfl) (by rw [← ht, Nat.sub_add_cancel pp.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)])
      fun V' pl' => let ⟨h', m', e'⟩ := K V' pl'; ⟨h' / t, div_mem m' k1.1, by rw [map_div₀, map_pow, e', map_div₀, div_pow]⟩
    exact ⟨t * g, mul_mem k1.1 mg, u, mu, u1, by rw [mul_pow, mul_assoc, ← k, mul_div_cancel₀ _ (pow_ne_zero _ t0)]⟩) _ (sa mb e) e
      fun V pl => let ⟨h, m, e⟩ := exists_valuation_eq_pow_of_dividesOrders gn du pl; ⟨c • b * h, mul_mem (L.smul_mem (a0_L b1)) m, by rw [← smul_mul_assoc, ← smul_pow, map_mul, map_pow, e, map_mul, mul_pow]⟩
  obtain ⟨h, mh, G, mG, η, k', o⟩ := a0_nf na vc z p2 pt gd hA pa mu u1 (nd u (a0_L (hA.1 mu)) (by rintro rfl; simp at u1))
  refine ⟨g * h / c • b, div_mem (mul_mem mg mh) (L.smul_mem (a0_L b1)), G, mG, η, ?_, o⟩
  rw [div_pow, div_mul_eq_mul_div, mul_pow, mul_assoc, ← k', ← k, ← smul_mul_assoc, ← smul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ c0)]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
