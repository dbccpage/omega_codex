import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {x : F} {W : ValuationSubring F} {ζ : Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (z : IsPrimitiveRoot ζ p)
include na vc z
theorem a0_bin {c : Qb p} (c1 : ‖ζ - 1‖ ≤ ‖c‖) (c2 : ‖c‖ ≤ 1) {a e : F} (a1 : v a ≤ 1) (e1 : v e ≤ 1) : ∃ r, (a + c • e) ^ p = a ^ p + c ^ p • (e ^ p + r) ∧ v r * ‖c‖ ≤ ‖ζ - 1‖ := by
  have pp : p.Prime := Fact.out
  obtain ⟨p0, -⟩ := norm_sub_one_pos_and_lt_one z
  have c0 := p0.trans_le c1
  obtain ⟨w, k⟩ := exists_add_pow_prime_eq pp (⟨a, a1⟩ : integralElementsSubring₂ na) ⟨c • e, (abv_smul_eq_norm_mul vc _ _).trans_le (mul_le_one₀ c2 (v.nonneg _) e1)⟩
  replace k : (a + c • e) ^ p = a ^ p + (c • e) ^ p + p * a * c • e * w := congrArg Subtype.val k
  refine ⟨(c ^ p)⁻¹ • c • (p * (a * e * w)), by rw [k, smul_add, smul_inv_smul₀ (pow_ne_zero _ (norm_pos_iff.1 c0)), smul_pow, Algebra.smul_def c, Algebra.smul_def c]; ring, ?_⟩
  obtain ⟨κ, k1, k2, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  have := congrArg v k1
  rw [abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc, k2, mul_one, norm_pow] at this
  rw [abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc, norm_inv, norm_pow, mul_assoc, inv_mul_le_iff₀ (pow_pos c0 _), map_mul]
  have w1 : v (a * e * w) ≤ 1 := (integralElementsSubring₂ na).mul_mem (mul_mem a1 e1) w.2
  generalize v (p : F) = q at *
  generalize ‖ζ - 1‖ = l at *
  generalize ‖c‖ = n at *
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' pp.two_le
  rw [hm] at this ⊢
  obtain rfl : q = l ^ (m + 1) := mul_left_cancel₀ p0.ne' (this.trans (by ring))
  calc _ = (l ^ m * v (a * e * w)) * (n * n * l) := by ring
    _ ≤ (n ^ m * 1) * (n * n * l) := by gcongr
    _ = _ := by ring
theorem a0_nf (p2 : p ≠ 2) (pt : IsSpecialFibrePoint₂ p v W) (gd : Gd v D L x) {A : Subring F} (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W) (pa : ∀ g ∈ L, v g = 1 → ∃ a ∈ A, ∀ c : Qb p, c • (g - a) ∈ W → v (c • (g - a)) < 1)
    {u : F} (mu : u ∈ A) (u1 : W.valuation u = 1) (nd : ndN v L ζ u) :
    ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, ∃ η : Qb p, u = g ^ p * (1 + η ^ p • G) ∧ W.valuation (1 + η ^ p • G) = 1 ∧ (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G) := by
  have pp : p.Prime := Fact.out
  obtain ⟨p0, p1⟩ := norm_sub_one_pos_and_lt_one z
  obtain ⟨g, mg, G, mG, η, e, G1, o⟩ := nd
  have ⟨h1, h2⟩ : ‖ζ - 1‖ ≤ ‖η‖ ∧ ‖η‖ ≤ 1 := o.elim (fun o => by rw [o]; exact ⟨le_rfl, p1.le⟩) fun o => ⟨o.1.le, o.2.1⟩
  have h0 := norm_pos_iff.1 (p0.trans_le h1)
  have r1 : ∀ {a : F}, v (a ^ p) ≤ 1 → v a ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (v.map_pow _ _ ▸ h)
  have G2 : v (η ^ p • G) ≤ ‖η‖ ^ p := by rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
  have G3 : ‖η‖ < 1 → W.valuation (1 + η ^ p • G) = 1 := fun l => W.valuation.map_one_add_of_lt (a0_lt pt (G2.trans_lt (pow_lt_one₀ (norm_nonneg _) l pp.ne_zero)))
  have g1 : v g = 1 := by
    have : v (1 + η ^ p • G) = 1 := h2.lt_or_eq.elim (fun l => a0_v1 pt (G3 l)) fun l => le_antisymm (abv_add_le_of_le_of_le na v.map_one.le (by simpa [l] using G2)) (by
      have := (o.resolve_left fun o => p1.ne (o ▸ l)).2.2.2.2 _ (neg_mem (L.algebraMap_mem η⁻¹))
      rwa [(pp.odd_of_ne_two p2).neg_pow, sub_neg_eq_add, ← one_mul (v _), ← one_pow p, ← l, ← norm_pow, ← abv_smul_eq_norm_mul vc, smul_add, ← map_pow, Algebra.smul_def _ (algebraMap _ _ _), ← map_mul, ← mul_pow,
        mul_inv_cancel₀ h0, one_pow, map_one, add_comm, norm_pow, l, one_pow] at this)
    have k := a0_v1 pt u1
    rwa [e, map_mul, this, mul_one, map_pow, pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero] at k
  obtain ⟨a, ma, a1, a2⟩ : ∃ a ∈ A, W.valuation a = 1 ∧ v (g - a) ≤ ‖η‖ := by
    rcases h2.lt_or_eq with l | l
    swap
    · exact ⟨1, one_mem _, map_one _, l ▸ abv_sub_le_of_le_of_le na g1.le v.map_one.le⟩
    obtain ⟨a, ma, k⟩ := pa g mg g1
    have g2 : W.valuation g = 1 := by rwa [e, map_mul, G3 l, mul_one, map_pow, pow_eq_one_iff_of_nonneg zero_le pp.ne_zero] at u1
    have aW := a0_W pt (hA.1 ma)
    have q1 : v (g - a) < 1 := by simpa using k 1 (by simpa using sub_mem ((W.valuation_le_one_iff _).1 g2.le) aW)
    refine ⟨a, ma, (W.valuation.map_eq_of_sub_lt (by rw [g2, Valuation.map_sub_swap]; exact a0_lt pt q1)).trans g2, not_lt.1 fun q2 => ?_⟩
    obtain ⟨N, ϖ, -, n1, -, n2⟩ := gd.1.2.1 {⟨g - a, sub_mem mg (a0_L (hA.1 ma))⟩}
    have q0 := (norm_nonneg _).trans_lt q2
    obtain ⟨n, hn⟩ := (n2 _ (n1 _ (Finset.mem_singleton_self _))).1 (v.pos_iff.1 q0)
    rw [← norm_zpow] at hn
    generalize ϖ ^ n = c at hn
    dsimp only at hn
    rw [hn] at q0 q1 q2
    have c0 := norm_pos_iff.1 q0
    have e1 : v (c⁻¹ • (g - a)) = 1 := by rw [abv_smul_eq_norm_mul vc, hn, norm_inv, inv_mul_cancel₀ q0.ne']
    obtain ⟨r, k1, k2⟩ := a0_bin na vc z (h1.trans q2.le) q1.le (pt.1 a aW) e1.le
    rw [smul_inv_smul₀ c0, add_sub_cancel] at k1
    replace k2 : v r < 1 := (mul_lt_iff_lt_one_left q0).1 (k2.trans_lt (h1.trans_lt q2))
    have k3 : v ((c ^ p)⁻¹ • (g ^ p * η ^ p • G)) < 1 := by
      rw [abv_smul_eq_norm_mul vc, map_mul, map_pow, g1, one_pow, one_mul, norm_inv, norm_pow, inv_mul_lt_one₀ (pow_pos q0 _)]
      exact G2.trans_lt (pow_lt_pow_left₀ q2 (norm_nonneg _) pp.ne_zero)
    have k4 : (c ^ p)⁻¹ • (u - a ^ p) = (c⁻¹ • (g - a)) ^ p + (r + (c ^ p)⁻¹ • (g ^ p * η ^ p • G)) := by
      rw [e, mul_add, mul_one, add_sub_right_comm, smul_add, sub_eq_iff_eq_add'.2 k1, inv_smul_smul₀ (pow_ne_zero _ c0), add_assoc]
    have k5 := abv_add_lt_of_lt_of_lt na k2 k3
    have := a0_W pt (a0_sat pt gd (hA.1 (sub_mem mu (pow_mem ma p))) (c := (c ^ p)⁻¹) (k4 ▸ abv_add_le_of_le_of_le na (by rw [map_pow, e1, one_pow]) k5.le))
    rw [k4, add_mem_cancel_right (pt.2.1 _ k5), ← W.valuation_le_one_iff, map_pow, pow_le_one_iff pp.ne_zero, W.valuation_le_one_iff] at this
    exact (k _ this).ne e1
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have a3 := a0_v1 pt a1
  have aL := a0_L (hA.1 ma)
  have e1 : v (η⁻¹ • (g / a - 1)) ≤ 1 := by rwa [abv_smul_eq_norm_mul vc, div_sub_one a0, map_div₀, a3, div_one, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 h0)]
  have me : η⁻¹ • (g / a - 1) ∈ L := L.smul_mem (sub_mem (div_mem mg aL) (one_mem _))
  obtain ⟨r, k1, k2⟩ := a0_bin na vc z h1 h2 v.map_one.le e1
  rw [smul_inv_smul₀ h0, add_sub_cancel, one_pow] at k1
  generalize η⁻¹ • (g / a - 1) = ε at *
  have q1 : v (g / a) = 1 := by rw [map_div₀, g1, a3, div_one]
  have k3 : u * a⁻¹ ^ p = 1 + η ^ p • (ε ^ p + r + (g / a) ^ p * G) := by
    rw [smul_add, ← add_assoc, ← k1, e, ← mul_smul_comm]; ring
  have k4 : v (ε ^ p + r + (g / a) ^ p * G) ≤ 1 := (integralElementsSubring₂ na).add_mem (add_mem (pow_mem e1 _) ((mul_le_iff_le_one_left (norm_pos_iff.2 h0)).1 (k2.trans h1))) (mul_mem (pow_mem q1.le _) G1)
  have k5 := a0_sat pt gd (hA.1 (sub_mem (mul_mem mu (pow_mem (hA.2 (a0_inv (hA.1 ma) a1)) p)) (one_mem _))) (c := (η ^ p)⁻¹)
  rw [k3, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ h0)] at k5
  refine ⟨a, aL, _, k5 k4, η, by rw [← k3, mul_left_comm, ← mul_pow, mul_inv_cancel₀ a0, one_pow, mul_one], by rw [← k3]; simp [u1, a1], o.imp_right fun o => ⟨o.1, h2, a0_L (k5 k4), k4, fun β m => not_lt.1 fun l => (o.2.2.2.2 _ (div_mem (sub_mem m me) (div_mem mg aL))).not_gt ?_⟩⟩
  have β1 : v β ≤ 1 := r1 (by simpa using abv_sub_le_of_le_of_le na k4 l.le)
  have q0 : g / a ≠ 0 := v.ne_zero_iff.1 (q1 ▸ one_ne_zero)
  have vp : v p < 1 := by rw [← map_natCast (algebraMap (Qb p) F), vc]; exact AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have := abv_add_lt_of_lt_of_lt na (abv_sub_lt_of_lt_of_lt na l ((mul_lt_iff_lt_one_left (norm_pos_iff.2 h0)).1 (k2.trans_lt o.1))) ((abv_add_pow_sub_pow_sub_pow_le_abv_prime na pp (abv_sub_le_of_le_of_le na β1 e1) e1).trans_lt vp)
  rw [div_pow (β - ε), sub_div' (pow_ne_zero _ q0), map_div₀, map_pow, q1, one_pow, div_one]
  exact (congrArg v (by rw [sub_add_cancel]; ring)).trans_lt this
end
theorem a0_of (s0 : S0) (ds : ResidueDiscLemma) : A0 := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx O gd ζ y W z y0 my pt
  have pp : p.Prime := Fact.out
  obtain ⟨A, s, φ, hA, un, φs, h1, -, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx O gd).2 W pt
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af O) x W := Set.ext_iff.1 hA _
  have ht : Transcendental (Qb p) x := fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    simp at dx
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ T.KK := ⟨fun w => let ⟨U, h⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 w; (MarkedExtensions₂.M.isAlgebraic_and_exists_primitive_element_fixed_field T auxiliaryFullCondition mx ht U.toOpenSubgroup).1 w ((tower_mem_fixedField_iff T _ w).2 h)⟩
  have ur : ∀ V t, IsPlaceTrivialOnConstants (Qb p) V → IsParameterAt (fx _ T.af O) V t → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation t := fun V t pl h w l => by
    let P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) T.KK := ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem pl, pl.1⟩
    obtain ⟨U, hU⟩ := (SurfaceActionWeightCriterion.level_places_extend_and_restrict T ⊤ isOpen_univ).2 P
    obtain ⟨_, _, _, -⟩ := auxiliaryFullCondition.1
    obtain ⟨u, hu⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm U
    obtain ⟨-, a, b⟩ := SurfaceActionWeightCriterion.isUniformizer_tower_of_isUniformizer_base T auxiliaryFullCondition P U u hU hu
    exact (b w l).trans (h.2.2 _ (tower_fixedField_top_le T _ u.2) a)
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
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 my (al.1 _)
  have mf : (b * y) ^ p ∈ A := by
    rw [mul_pow, ← pow_sub_one_mul pp.ne_zero b, mul_assoc]; exact mul_mem (pow_mem (hA.2 b1) _) (hA.2 b2)
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  have c0 : c • b ≠ 0 := smul_ne_zero (by rintro rfl; simp [pp.ne_zero] at e) b0
  obtain ⟨g, mg, u, mu, u1, k⟩ := ind (fun f => ∀ y, y ^ p = f → ∃ g ∈ L, ∃ u ∈ A, W.valuation u = 1 ∧ f = g ^ p * u) (fun f m o ih y e => by
    obtain l | ⟨V, c, t, ht, c1, pl, l, k1, -, k2⟩ := st f m o
    · exact ⟨1, one_mem _, f, m, l, by simp⟩
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1).1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := ur V t pl k1 y (by rwa [← e, map_pow, pow_lt_one_iff pp.ne_zero] at l)
    have : ∀ k ≤ p, f / t ^ k ∈ A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ← e, map_pow]
        exact (pow_le_pow_left' y1 p).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    obtain ⟨g, mg, u, mu, u1, k⟩ := ih c c1 (p - 1) _ (this p le_rfl) (by rw [← ht, Nat.sub_add_cancel pp.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (y / t) (by rw [div_pow, e])
    exact ⟨t * g, mul_mem k1.1 mg, u, mu, u1, by rw [mul_pow, mul_assoc, ← k, mul_div_cancel₀ _ (pow_ne_zero _ t0)]⟩) _ (sa mf e) e _ (smul_pow ..)
  obtain ⟨h, mh, G, mG, η, k', o⟩ := a0_nf na vc z Y.odd pt gd hA pa mu u1 (nd u (a0_L (hA.1 mu)) (by rintro rfl; simp at u1))
  refine ⟨g * h / c • b, div_mem (mul_mem mg mh) (L.smul_mem (a0_L b1)), G, mG, η, ?_, o⟩
  rw [div_pow, div_mul_eq_mul_div, mul_pow, mul_assoc, ← k', ← k, ← smul_pow, ← smul_mul_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ c0)]
end ProPGrothendieck.CurveTowers.G
