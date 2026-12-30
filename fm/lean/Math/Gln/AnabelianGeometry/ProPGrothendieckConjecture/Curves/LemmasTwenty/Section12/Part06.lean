import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Kita
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField Finset ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.SurfaceActionLimitTower.A
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring)
open ProPGrothendieck.CurveTowers.C (c7H discRadiusOfRootOfUnity discRadiusOfRootOfUnity_spec val_one_add_sum_pow_sub_le norm_prime_eq_norm_primitiveRoot_sub_one_pow norm_natCast_prime_eq_inv₂)
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem compatible_roots_ne_zero_norm_bounds {ϱ : ℕ → Qb p} (r0 : ‖ϱ 0‖ ≤ 1) (r1 : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 2) (r2 : ∀ k, ϱ (k + 1) ^ p = ϱ k) (k : ℕ) : ϱ k ≠ 0 ∧ ‖ϱ k‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ k‖ ^ p ^ 2 := by
  have pp := hp.out
  have : ‖ϱ k‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ k‖ ^ p ^ 2 := by
    induction k with
    | zero => exact ⟨r0, r1⟩
    | succ k ih =>
      rw [← r2, norm_pow] at ih
      have := (pow_le_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 ih.1
      exact ⟨this, ih.2.trans (pow_le_pow_left₀ (by positivity) (pow_le_of_le_one (norm_nonneg _) this pp.ne_zero) _)⟩
  refine ⟨fun o => ?_, this⟩
  rw [o, norm_zero, zero_pow (pow_ne_zero _ pp.ne_zero)] at this
  exact this.2.not_gt (inv_pos.2 (Nat.cast_pos.2 pp.pos))
theorem norm_prime_div_mul_pow_le_discRadius (p2 : p ≠ 2) {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {θ : ℝ} (t0 : 0 < θ) (t1 : (p : ℝ)⁻¹ ≤ θ ^ p ^ 2) : ‖(p : Qb p)‖ / θ < 1 ∧
    ∀ e (μ : ℝ), 0 ≤ μ → μ ≤ 1 → μ ≤ discRadiusOfRootOfUnity ζ e → ‖(p : Qb p)‖ / θ * μ ^ p ≤ ‖(p : Qb p)‖ * discRadiusOfRootOfUnity ζ e := by
  have pp := hp.out
  have p3 : 3 ≤ p := by have := pp.two_le; omega
  have p1 : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have a := norm_prime_eq_norm_primitiveRoot_sub_one_pow z
  have q0 : p ^ 2 ≠ 0 := pow_ne_zero _ pp.ne_zero
  rw [← norm_natCast_prime_eq_inv₂, a] at t1
  have b : ‖ζ - 1‖ ≤ θ := le_of_pow_le_pow_left₀ q0 t0.le ((pow_le_pow_of_le_one l0.le l1.le (by have := Nat.sub_le p 1; nlinarith)).trans t1)
  have c : ‖(p : Qb p)‖ ≤ ‖ζ - 1‖ * θ := a.trans_le ((pow_le_pow_of_le_one l0.le l1.le (show 2 ≤ p - 1 by omega)).trans (by rw [sq]; gcongr))
  refine ⟨(div_lt_one t0).2 (c.trans_lt (mul_lt_of_lt_one_left t0 l1)), fun e μ m0 m1 m2 => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ t0).2 ?_) (norm_nonneg _)
  cases e with
  | zero =>
    rw [discRadiusOfRootOfUnity, pow_zero, Real.rpow_one, mul_right_comm, ← div_le_iff₀ (by linarith)]
    exact (div_le_div_of_nonneg_right (pow_le_one₀ m0 m1) (by linarith)).trans (by rwa [one_div, ← norm_natCast_prime_eq_inv₂])
  | succ e =>
    have d : μ ^ p ≤ ‖ζ - 1‖ := by
      refine (pow_le_pow_left₀ m0 m2 p).trans ?_
      rw [← ((discRadiusOfRootOfUnity_spec z).2.1 e).2.1, norm_natCast_prime_eq_inv₂, discRadiusOfRootOfUnity, mul_left_comm]
      refine mul_le_of_le_one_right l0.le ((inv_mul_le_one₀ (by linarith)).2 ?_)
      exact (Real.rpow_le_rpow_of_exponent_le p1.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p1.le))).trans_eq (Real.rpow_one _)
    rw [← mul_pow_sub_one pp.ne_zero]
    refine mul_le_mul m2 (le_of_pow_le_pow_left₀ q0 t0.le (le_trans ?_ t1)) (by positivity) (m0.trans m2)
    rw [pow_right_comm]
    refine pow_le_pow_left₀ (by positivity) ((pow_le_pow_of_le_one m0 m1 (by nlinarith)).trans d) _
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include vc
theorem exists_smul_absoluteValue_eq_one {s y : F} (sm : IsSmoothWithCoordinate v D L s) (y0 : y ≠ 0) (m : y ^ p ∈ L) : ∃ c : Qb p, v (c • y) = 1 := by
  obtain ⟨N, ϖ, -, h1, -, h2⟩ := sm.2.1 {⟨_, m⟩}
  obtain ⟨n, hn⟩ := (h2 _ (h1 _ (mem_singleton_self _))).1 (pow_ne_zero _ y0)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n)⁻¹ hp.out.pos
  refine ⟨b, (pow_eq_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ?_⟩
  rw [← map_pow, smul_pow, abv_smul_eq_norm_mul vc, hb, norm_inv, norm_zpow, ← hn, inv_mul_cancel₀ (v.ne_zero (pow_ne_zero _ y0))]
include na
theorem exists_one_add_eq_pow_mul_one_add (p2 : p ≠ 2) {L' : IntermediateField (Qb p) F} (le : L ≤ L') {s w Z : F} (sm : IsSmoothWithCoordinate v D L s) (m : w ∈ L') (w1 : v w ≤ 1) {r ρ : ℝ} (e1 : v (s - w ^ p) ≤ r) (r1 : r < 1) (mZ : Z ∈ L) (z1 : v (1 + Z) = 1) (r0 : 0 ≤ ρ)
    (hr : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → μ ≤ ρ → r * μ ^ p ≤ ‖(p : Qb p)‖ * ρ) (h : v Z ≤ ρ ^ p) : ∃ g ∈ L', ∃ Z' ∈ L', 1 + Z = g ^ p * (1 + Z') ∧ v g = 1 ∧ v Z' ≤ ‖(p : Qb p)‖ * ρ := by
  have pp := hp.out
  have vp : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) F)]
  have p1 : v p < 1 := vp ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have r2 := (v.nonneg _).trans e1
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ, 0 ≤ μ ∧ μ ≤ 1 ∧ μ ≤ ρ ∧ v Z ≤ μ ^ p := (le_total ρ 1).elim (fun o => ⟨ρ, r0, o, le_rfl, h⟩) fun o => ⟨1, zero_le_one, le_rfl, o, by simpa using abv_sub_le_of_le_of_le na z1.le v.map_one.le⟩
  obtain ⟨s1, s2⟩ := s0_holds p F v D L p2 na vc _ sm
  obtain ⟨b, hb⟩ := (s2 Z mZ).1
  have vb : ∀ i, v (b i) ^ p ≤ μ ^ p := fun i => (s1 b i).trans (le_trans (by simpa using abv_sub_le_of_le_of_le na le_rfl (hb.trans (mul_le_of_le_one_right (v.nonneg Z) p1.le))) m3)
  obtain ⟨f1, f2⟩ := val_one_add_sum_pow_sub_le (p := p) na univ (a := fun i : Fin p => w ^ i.1 * b i) m0 m1 fun i =>
    st_mul ((integralElementsSubring₂ na).pow_mem w1 _) ((pow_le_pow_iff_left₀ (v.nonneg _) m0 pp.ne_zero).1 (vb i))
  have e3 : v (∑ i, s ^ i.1 * (b i).1 ^ p - ∑ i, (w ^ i.1 * b i) ^ p) ≤ r * μ ^ p := by
    rw [← sum_sub_distrib]
    refine sum_induction _ (v · ≤ r * μ ^ p) (fun _ _ => abv_add_le_of_le_of_le na) (v.map_zero.trans_le (by positivity)) fun i _ => ?_
    rw [mul_pow, pow_right_comm, ← sub_mul, map_mul, map_pow v (b i).1]
    exact mul_le_mul ((abv_pow_sub_pow_le_abv_sub na sm.1.2.1 ((integralElementsSubring₂ na).pow_mem w1 p) _).trans e1) (vb i) (by positivity) r2
  have mg : 1 + ∑ i : Fin p, w ^ i.1 * b i ∈ L' := add_mem (one_mem _) (sum_mem fun i _ => mul_mem (pow_mem m _) (le (b i).2))
  generalize 1 + ∑ i : Fin p, w ^ i.1 * b i = g at *
  have e := abv_add_le_of_le_of_le na ((abv_sub_le_of_le_of_le na (hb.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (m3.trans (pow_le_of_le_one m0 m1 pp.ne_zero)) (v.nonneg _)))) f2).trans (le_max_left _ _)) (e3.trans (le_max_right _ _))
  rw [show ∀ a b c d : F, a - b - (c - (1 + d)) + (b - d) = 1 + a - c from fun _ _ _ _ => by ring] at e
  have g1 : v g = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by
    rw [← map_pow, ← z1]; exact abv_eq_of_abv_sub_lt₂ na (by rw [v.map_sub, z1]; exact e.trans_lt (max_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) p1 m1) (mul_lt_one_of_nonneg_of_lt_one_left r2 r1 (pow_le_one₀ m0 m1)))))
  have g0 : g ≠ 0 := v.ne_zero_iff.1 (g1 ▸ one_ne_zero)
  refine ⟨g, mg, _, div_mem (sub_mem (add_mem (one_mem _) (le mZ)) (pow_mem mg p)) (pow_mem mg p), by field_simp; ring, g1, ?_⟩
  rw [map_div₀, map_pow, g1, one_pow, div_one]
  exact e.trans (max_le (vp ▸ mul_le_mul_of_nonneg_left m2 (v.nonneg _)) (hr μ m0 m1 m2))
end
theorem disc_of_level_regularAtPlacesSubring (pt : LocalDiscPointsLemma) (c2 : C2) (c3 : C3) : ForAllLocalCyclicData fun p _ _ T v D ζ ϱ τ _ _ W _ => ∀ l u L, IsLocalLevelParameter T ζ ϱ τ W l u → L = fx (Qb p) T.af (CyclicTowerLevel₂ τ l) → v (1 + ϱ l • (u - 1)) = 1 ∧
    c7H v D L (regularAtPlacesSubring (PlaceLiesInLocalDisc p W)) u (IsPointOverUnramifiedTower T v W) ∧ ∀ y ≠ 0, y ^ p ∈ L → ∃ g ∈ L, g * y ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) ∧ v (g * y) = 1 ∧ ∀ z, IsPointOverUnramifiedTower T v W z → ‖z (g * y)‖ = 1 := by
  intro p hp Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 W s co wm
  have s0 : D s ≠ 0 := fun o => by simp [o] at wm
  have H := d8_set pt p Y T v D x ζ O na vc sx dx vi iv z W s co s0
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x ζ O na vc sx dx vi iv z W s co
  obtain ⟨k1, k2⟩ := c3 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 W s co wm
  rintro l u _ uk rfl
  obtain ⟨ρ0, ρ1, -⟩ := compatible_roots_ne_zero_norm_bounds r0 r1 (fun k => (r2 k).1) l
  obtain ⟨v1, q1, -, q3, q4, q5⟩ := (k2 l uk.1).2 u uk
  have sm := c2 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 u l uk.1 uk.2.1 v1.le
  have d1 : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W), D a / D u ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun a m => div_mul_div_cancel₀ (a := D a) (c := D u) s0 ▸ (regularAtPlacesSubring _).mul_mem ((p3 _).1 (p1 a ((p3 a).2 m))) ((p3 _).1 q1)
  have w0 : ϱ l • (u - 1) ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := Algebra.smul_def (ϱ l) (u - 1) ▸ mul_mem (algebraMap_mem_regularAtPlacesSubring₄ H _) (sub_mem ((p3 _).1 uk.2.2.1) (one_mem _))
  have ρ2 := (map_ne_zero (algebraMap _ T.KK)).2 ρ0
  have vw : v (1 + ϱ l • (u - 1)) ≤ 1 := abv_add_le_of_le_of_le na v.map_one.le (by rw [abv_smul_eq_norm_mul vc]; exact mul_le_one₀ ρ1 (v.nonneg _) (abv_sub_le_of_le_of_le na v1.le v.map_one.le))
  set w := 1 + ϱ l • (u - 1) with hw
  have w1 : w ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := add_mem (one_mem _) w0
  have cw : ∀ c : Qb p, (ϱ l)⁻¹ • (w - algebraMap _ _ c) = u - algebraMap _ _ (1 + (ϱ l)⁻¹ * (c - 1)) := fun c => by
    simp only [hw, Algebra.smul_def, map_add, map_mul, map_sub, map_one, map_inv₀]
    field
  have cv : ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → mxE V w c → mxE V u (1 + (ϱ l)⁻¹ * (c - 1)) := fun V c sz e => by
    rw [mxE, ← cw, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (place_algebraMap_mem sz.1 _))).trans_lt e
  have pv : ∀ V, PlaceLiesInLocalDisc p W V → ∃ y, IsPointOverUnramifiedTower T v W y ∧ ∀ a (c : Qb p), mxE V a c → y a = c := fun V sz => by
    obtain ⟨d, h⟩ := (k1 (vl (algebraMap (Qb p) ℂ_[p]) · V) ⟨fun c => placeValue_algebraMap₄ _ sz.1 c, fun a m b n => by
      obtain ⟨c, e⟩ := H.res sz ((p3 a).1 m V sz)
      obtain ⟨c', e'⟩ := H.res sz ((p3 b).1 n V sz)
      simp only [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e', placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_add_sub_lt_one e e'), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_mul_sub_lt_one sz.1 e e'), map_add, map_mul, and_self], fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩).1
    refine ⟨_, ((k1 _ h.1).2 h d⁻¹).2 (iv _), fun a c e => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e]
    rfl
  have n1 : ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → mxE V u c → ‖c - 1‖ < 1 := fun V c sz e => by
    obtain ⟨y, a, b⟩ := pv V sz
    have := (q3 c).2 ⟨y, a, b u c e⟩
    rwa [PadicComplex.coe_eq, ← map_one (algebraMap (Qb p) ℂ_[p]), ← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
  have nc : ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → mxE V w c → ‖c - 1‖ < 1 := fun V c sz e => by
    have := n1 V _ sz (cv V c sz e)
    rw [add_sub_cancel_left, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 ρ0)] at this
    exact this.trans_le ρ1
  have w2 : w⁻¹ ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun V sz => by_contra fun n => by simpa using nc V 0 sz (by rw [mxE, map_zero, sub_zero]; exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr n))
  replace vw : v w = 1 := vw.eq_of_not_lt fun o => by
    obtain ⟨V, sz⟩ := H.ne
    obtain ⟨c, e⟩ := H.res sz (w1 V sz)
    simpa using (ProPGrothendieck.CurveTowers.C.norm_sub_le_max_of_isUltrametricDist _ _).trans_lt (max_lt ((H.bd sz w1 e).trans_lt o) (nc V c sz e))
  replace sm := (sm vw).1
  have d0 := sm.2.2.2.1
  have dw : D w = algebraMap _ _ (ϱ l) * D u := by rw [hw, map_add, D.map_smul, map_sub, D.map_one_eq_zero, zero_add, sub_zero, Algebra.smul_def]
  have w3 : D w ≠ 0 := dw ▸ mul_ne_zero ρ2 d0
  have w4 : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W), D a / D w ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun a m => by
    rw [dw, mul_comm, ← div_div, div_eq_mul_inv, ← map_inv₀]
    exact mul_mem (d1 a m) (algebraMap_mem_regularAtPlacesSubring₄ H _)
  have ku : ∀ d, T.af d w = ζ l ^ (τ d).toAdd.appr l • w := fun d => uk.2.1.2 ⟨d, trivial⟩
  have uU : w ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l) := add_mem (one_mem _) ((fx _ _ _).smul_mem (sub_mem sm.1.1 (one_mem _)))
  have uq := (mem_fixedField_top_iff T _).1 (pow_mem_fixedField_of_action_eq_root_smul (z l).1.pow_eq_one fun d _ => ku d)
  have h2 : ∀ V V' (c : Qb p), PlaceLiesInLocalDisc p W V → PlaceLiesInLocalDisc p W V' → mxE V w c → mxE V' w c → ∃ d ∈ CyclicTowerLevel₂ τ l, ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun V V' c sz sz' e e' => by
    obtain ⟨y, a, b⟩ := pv V sz
    obtain ⟨y', a', b'⟩ := pv V' sz'
    obtain ⟨g, -, i⟩ := H.t2 sz
    obtain ⟨g', -, i'⟩ := H.t2 sz'
    obtain ⟨d, -, o⟩ := (q4 y y' a a').2 ((b u _ (cv V c sz e)).trans (b' u _ (cv V' c sz' e')).symm)
    have := o s ((p3 s).2 fun V k => let ⟨_, _, i⟩ := H.t2 k; mem_place_of_valuation_sub_lt_one₃ k.1 i)
    rw [Function.comp_apply, H.tM, b s g i, b' s g' i'] at this
    obtain rfl := (algebraMap (Qb p) ℂ_[p]).injective this
    obtain ⟨d, j⟩ := H.cj sz sz' i i'
    have := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) j _).2 e'
    rw [RingHom.coe_coe, map_sub, T.lin.1, ku, Algebra.smul_def] at this
    have := (mul_eq_right₀ (by rintro rfl; exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (show V.valuation w < 1 by simpa using e)).elim uk.2.1.1 (· (w2 V sz)))).1 (place_residue_unique sz.1 (place_valuation_mul_sub_lt_one sz.1 (c := ζ l ^ (τ d).toAdd.appr l) (by simp) e) this)
    exact ⟨d, mem_iff_toZModPow_eq_zero.2 ((ZMod.natCast_eq_zero_iff _ _).2 ((z l).1.dvd_of_pow_eq_one _ this)), j⟩
  have dv : ∀ y ≠ 0, y ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l) → ∃ g h, (g ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) ∧ g ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l)) ∧ (h ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) ∧ h ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l)) ∧ g / h * y ≠ 0 ∧
      g / h * y ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) ∧ (g / h * y)⁻¹ ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun y y0 m => by
    obtain ⟨g, a, h, b, k⟩ := exists_mul_div_valuation_eq_one H w1 w2 (NeZero.ne _) uq w3 w4 uU h2 y0 m (M := (regularAtPlacesSubring (PlaceLiesInLocalDisc p W)).toSubmonoid ⊓ (fx (Qb p) T.af (CyclicTowerLevel₂ τ l)).toSubmonoid) fun V c _ _ =>
      ⟨(regularAtPlacesSubring _).sub_mem w1 (algebraMap_mem_regularAtPlacesSubring₄ H c), (fx _ _ _).sub_mem uU (IntermediateField.algebraMap_mem _ c)⟩
    rw [mul_div_right_comm] at k
    have o : g / h * y ≠ 0 := fun o => H.ne.elim fun V i => by simpa [o] using k V i
    exact ⟨g, h, a, b, o, fun V i => ((valuation_eq_one_iff_mem_and_inv_mem₂₂ o).1 (k V i)).1, fun V i => ((valuation_eq_one_iff_mem_and_inv_mem₂₂ o).1 (k V i)).2⟩
  have sR : ∀ (c : Qb p), ∀ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W), c • a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun c a m => Algebra.smul_def c a ▸ mul_mem (algebraMap_mem_regularAtPlacesSubring₄ H c) m
  have z1 : ∀ z, IsPointOverUnramifiedTower T v W z → z 1 = 1 := fun z n => by simpa [PadicComplex.coe_eq] using n.1.1 1
  refine ⟨vw, ⟨fun z n => ⟨z1 z n, fun a b c d => n.1.2.1 a ((p3 _).2 b) c ((p3 _).2 d)⟩, q3, fun a b c => (q5 a ((p3 _).2 b) fun d k => (padicTower_mem_fixedField_iff T _ a).1 c d k.2).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩,
    fun a b c => ⟨d1 a b, (deriv_div_deriv_mem_and_abv_le sm c).1⟩, fun e m => ?_⟩, fun y y0 m => ?_⟩
  · obtain rfl | e0 := eq_or_ne e 0
    · exact ⟨1, one_mem _, one_mem _, v.map_one, by simp⟩
    obtain ⟨g, h, a, b, o, k, -⟩ := dv e e0 (pow_mem m _)
    obtain ⟨g0, h0⟩ := div_ne_zero_iff.1 (left_ne_zero_of_mul o)
    obtain ⟨c, hc⟩ := exists_smul_absoluteValue_eq_one vc sm g0 (pow_mem a.2 _)
    refine ⟨_, sR c _ a.1, smul_mem _ a.2, hc, ?_⟩
    rw [smul_mul_assoc, ← mul_div_cancel₀ g h0, mul_assoc]
    exact sR c _ (mul_mem b.1 k)
  obtain ⟨g, h, a, b, o, k, k'⟩ := dv y y0 m
  obtain ⟨c, hc⟩ := exists_smul_absoluteValue_eq_one vc sm o (by rw [mul_pow]; exact mul_mem (pow_mem (div_mem a.2 b.2) _) m)
  refine ⟨c • (g / h), smul_mem _ (div_mem a.2 b.2), ?_⟩
  rw [smul_mul_assoc]
  have yR := sR c _ k
  have yI := sR c⁻¹ _ k'
  rw [← smul_inv₀] at yI
  generalize c • (g / h * y) = y at *
  refine ⟨yR, hc, fun z o => (((p4 z o.1).1 _ ((p3 _).2 yR)).trans_eq hc).eq_of_not_lt fun l => ?_⟩
  have := (o.1.2.1 _ ((p3 _).2 yI) _ ((p3 _).2 yR)).2
  rw [inv_mul_cancel₀ (v.ne_zero_iff.1 (hc ▸ one_ne_zero))] at this
  refine (mul_lt_one_of_nonneg_of_lt_one_right (((p4 z o.1).1 _ ((p3 _).2 yI)).trans_eq (by rw [map_inv₀, hc, inv_one])) (norm_nonneg _) l).ne ?_
  rw [← norm_mul, ← this, z1 z o, norm_one]
end ProPGrothendieck.CurveTowers.T.L
