import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.CurveTowers.X.L hiding CompleteCircleData D1 ForallTowerCharacterSequences CompleteLevelParameterLemma D5 D8 CompleteCoreLemma
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (val_mul_lt_of_le_one_of_lt val_prime_eq_norm val_pow_sub_self_sub_lt_one_of_one_add_smul_pow exists_seq_pow_eq_neg_prime_mul val_inv_smul_div_sub_div_lt_one)
set_option maxHeartbeats 800000 in
theorem t1_d8 (ls : T.L.AllLocalLayersSmooth) (kU : T.L.LocalKummerFormExists) (pt : LocalDiscPointsLemma) (c2 : T.L.C2) (c3 : C3) : D8 := by
  rintro p hp Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ _ r0 r1 r2 mx vm ld τ1 S e 𝓃 rfl ⟨ρ1, mS, vS, -, nc, ⟨n2, pn, q4⟩, -, κ₁, κ6, lf⟩ k j n k2 kj n1
  obtain ⟨i, rfl⟩ : ∃ i, j = k + (i + 1) := ⟨j - k - 1, by omega⟩
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z1
  have w1 : ∀ k, ‖ζ k - 1‖ < 1 := fun k => AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime_pow₅ k (by simp [(z k).1.pow_eq_one])
  have w2 : ‖ζ 1 - 1‖ ≤ ‖ζ k - 1‖ := monotone_nat_of_le_succ (f := fun k => ‖ζ k - 1‖) (fun k => by
    have := abv_pow_sub_pow_le_abv_sub (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) (a := ζ (k + 1)) (b := 1) ((ProPGrothendieck.CurveTowers.R.norm_eq_of_norm_sub_lt_norm₃ (b := 1) (by simpa using w1 (k + 1))).trans norm_one).le (norm_one (α := Qb p)).le p
    rwa [(z k).2, one_pow] at this) (by omega)
  have p1 := ProPGrothendieck.CurveTowers.R.cl_p (p := p)
  have p2 : 2 < p := by have := hp.out.two_le; have := Y.odd; omega
  have ρ0 : 0 < ‖ϱ 0‖ := (norm_nonneg _).lt_of_ne' fun o => (inv_pos.2 (one_pos.trans p1)).not_ge (by rwa [o, zero_pow (NeZero.ne _)] at r1)
  have ρn : ∀ l, ‖ϱ l‖ ^ p ^ l = ‖ϱ 0‖ := fun l => by
    induction l with
    | zero => simp
    | succ l h => rw [pow_succ', pow_mul, ← norm_pow (ϱ _) p, (r2 l).1, h]
  have ρl : ∀ l, ϱ l ≠ 0 ∧ ‖ϱ l‖ < 1 ∧ ‖ϱ 0‖ ≤ ‖ϱ l‖ := fun l => by
    have := lt_of_pow_lt_pow_left₀ (p ^ l) zero_le_one (show ‖ϱ l‖ ^ _ < _ by rwa [ρn, one_pow])
    have o := (ρn l).ge.trans (pow_le_of_le_one (norm_nonneg _) this.le (NeZero.ne _))
    exact ⟨norm_pos_iff.1 (ρ0.trans_le o), this, o⟩
  have p3 : ‖(p : Qb p)‖ < ‖ϱ 0‖ ^ (𝓃 + 2) := by
    rw [ProPGrothendieck.CurveTowers.R.hasValuationEq_prime_one, Real.rpow_neg_one]
    exact q4.trans_le (pow_le_pow_of_le_one ρ0.le r0 (by nlinarith))
  have p4 : ∀ l m, m ≤ 𝓃 + 2 → ‖(p : Qb p)‖ < ‖ϱ l‖ ^ m := fun l m o => p3.trans_le ((pow_le_pow_of_le_one ρ0.le r0 o).trans (pow_le_pow_left₀ ρ0.le (ρl l).2.2 m))
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = (ζ k - 1) / ϱ k := ⟨_, rfl⟩
  have w7 : ‖ϖ‖ < ‖ϱ k‖ ^ (𝓃 + 1) := by
    have := abv_add_pow_prime_pow_sub_le (p := p) (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) (norm_one (α := Qb p)).le (w1 k).le k
    rw [add_sub_cancel, (z k).1.pow_eq_one, one_pow, sub_self, zero_sub, AbsoluteValue.map_neg, map_pow] at this
    rw [hϖ, norm_div, div_lt_iff₀ (norm_pos_iff.2 (ρl k).1), ← pow_succ]
    exact lt_of_pow_lt_pow_left₀ (p ^ k) (by positivity) (by rw [pow_right_comm, ρn]; exact this.trans_lt p3)
  have w5 := w7.trans_le (pow_le_pow_of_le_one (norm_nonneg _) (ρl k).2.1.le (show 2 ≤ _ by omega))
  have ϱ0 := (ρl k).1
  have ϱ3 : ‖ϱ k‖ ^ (𝓃 + 1) ≤ ‖ϱ k‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (ρl k).2.1.le (by omega)
  have ϱ4 := ϱ3.trans_lt (pow_lt_one₀ (norm_nonneg _) (ρl k).2.1 two_ne_zero)
  obtain ⟨κ₀, κ7⟩ : ∃ κ₀, κ₁ * 𝓃 ^ n = κ₀ := ⟨_, rfl⟩
  have κ5 : ‖κ₀‖ = 1 := by rw [← κ7, norm_mul, κ6, norm_pow, AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one pn, one_pow, one_mul]
  have w6 : ‖ϖ‖ < 1 := w5.trans_le (pow_le_one₀ (norm_nonneg _) (ρl k).2.1.le)
  replace w2 : ‖ζ 1 - 1‖ ≤ ‖ϖ‖ := w2.trans (by rw [hϖ, norm_div]; exact le_div_self (norm_nonneg _) (norm_pos_iff.2 (ρl k).1) (ρl k).2.1.le)
  have w0 := norm_pos_iff.1 (l0.trans_le w2)
  have w4 : ∀ n, ‖ϖ ^ n * ϱ k ^ (𝓃 + 1)‖ ≤ ‖ϱ k‖ ^ (𝓃 + 1) := fun n => by rw [norm_mul, norm_pow, norm_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) w6.le)
  have w3 := fun n => (w4 n).trans_lt ϱ4
  have w9 : ∀ n, ϖ ^ n * ϱ k ^ (𝓃 + 1) ≠ 0 := fun n => mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ ϱ0)
  obtain ⟨η, η0, η1⟩ := exists_seq_pow_eq_neg_prime_mul z1 (by
    rw [norm_mul, norm_pow, norm_pow]
    exact ((pow_le_pow_of_le_one l0.le l1.le (by omega)).trans_eq (pow_succ _ n)).trans_lt (mul_lt_mul' (pow_le_pow_left₀ l0.le w2 _) (w2.trans_lt w7) l0.le (pow_pos (l0.trans_le w2) _))) (w3 n)
  have ηb : ∀ i, ‖η i‖ ^ (p - 1) < ‖ϱ (k + i)‖ := fun i => by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (((pow_mul _ _ _).ge.trans_lt (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (η1 i).2.1) (η1 i).2.2.1 (show p < _ by omega))).trans_le ?_)
    rw [← norm_pow]
    cases i with
    | zero => rw [η0]; exact (w4 n).trans ϱ3
    | succ i => rw [(η1 i).1, norm_neg, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (η1 i).2.2.1.le).trans (p4 _ 2 (by omega)).le
  obtain ⟨c, hc⟩ : ∃ c, c = η (i + 1) ^ p / (ζ 1 - 1) ^ p := ⟨_, rfl⟩
  obtain ⟨c1, c4, c5⟩ := (η1 i).2.2.2 c hc
  have S0 := v.ne_zero_iff.1 (vS ▸ one_ne_zero)
  have S1 := v.ne_zero_iff.1 (vm ▸ one_ne_zero)
  obtain ⟨κ, κ2⟩ := IsAlgClosed.exists_pow_nat_eq κ₀ (pow_pos hp.out.pos (k + (i + 1)))
  have κ1 : ‖κ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (by rwa [← norm_pow, κ2])
  have nc' : ‖c‖ = ‖c * κ‖ := by rw [norm_mul, κ1, mul_one]
  refine ⟨c * κ, nc' ▸ le_of_pow_le_pow_left₀ (NeZero.ne (p ^ i)) (by positivity) (c5.trans_eq ?_), fun W ω s u hs ω1 co ⟨uk, uq⟩ => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (p : ℝ) ^ (k + 1) / p ^ (k + (i + 1)) * (p ^ i : ℕ) = 1 by push_cast; field, Real.rpow_one]
  have wm : W.valuation (D S / D s) = 1 := by rw [hs, map_sub, D.map_algebraMap, sub_zero, div_self S1, map_one]
  obtain ⟨R, hR, rc, ra, lv⟩ := localKummerRoot_logDeriv_mem_and_leadApproximation ls kU pt c2 c3 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ _ r0 r1 r2 mx vm ld τ1 W s co wm
  replace lv := fun l u h => lv l u _ (ρl l).1 (ρl l).2.1 h rfl
  obtain ⟨-, k3⟩ := c3 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ _ r0 r1 r2 mx vm ld τ1 W s co wm
  have vp : v p < 1 := val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  have gm : ∀ {l y G} {ε : Y.Q → ℕ} {c : Qb p}, y ∈ R → (∀ d ∈ CyclicTowerLevel₂ τ l, T.af d y = ζ 1 ^ ε d • y) → c ≠ 0 → y ^ p = 1 + c • G → G ∈ R ∧ G ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l) := fun {l y G ε c} a b o h => by
    rw [← inv_smul_smul₀ o G, ← sub_eq_iff_eq_add'.2 h]
    exact ⟨rs _ (sub_mem (pow_mem a p) (one_mem _)), (fx _ _ _).smul_mem (sub_mem (pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one b) (one_mem _))⟩
  have le : ∀ {a b}, v (a - b) < 1 → v b ≤ 1 → v a ≤ 1 := fun h k => by simpa using abv_add_le_of_le_of_le na h.le k
  have tr : ∀ {a b c}, v (a - b) < 1 → v (b - c) < 1 → v (a - c) < 1 := fun h k => by simpa using abv_add_lt_of_lt_of_lt na h k
  have pw : ∀ {a b} n, v (a - b) < 1 → v b ≤ 1 → v (a ^ n - b ^ n) < 1 := fun n h k => (abv_pow_sub_pow_le_abv_sub na (le h k) k n).trans_lt h
  have I : ∀ i u, IsLocalLevelParameter T ζ ϱ τ W (k + i) u → ∃ y ∈ R, ∃ G, (∀ d ∈ CyclicTowerLevel₂ τ (k + i), T.af d y = ζ 1 ^ (((cj T₀ - 1) ^ n) (e k) d).appr 1 • y) ∧ y ^ p = 1 + η i ^ p • G ∧ v G ≤ 1 ∧
      v ((D G / D u) ^ p ^ (k + i) - κ₀ • S ^ (𝓃 - n)) < 1 := fun i => by
    induction i with
    | succ i ih =>
      intro u uk
      have v1 := ((k3 _ uk.1).2 u uk).1
      obtain ⟨u', hu⟩ : ∃ u', u' = 1 + (ϱ (k + i + 1) ^ p)⁻¹ • ((1 + ϱ (k + i + 1) • (u - 1)) ^ p - 1) := ⟨_, rfl⟩
      obtain ⟨e1, e2⟩ := abv_sub_pow_and_abv_deriv_le_level_down (D := D) na vc (ρl _).1 (ρl _).2.1.le v1.le hu
      rw [(r2 _).1] at hu e1 e2
      have t0 := norm_pos_iff.2 (ρl (k + i)).1
      have t1 := le_div_self (v.nonneg p) t0 (ρl _).2.1.le
      have t2 : v p / ‖ϱ (k + i)‖ < 1 := (div_lt_one t0).2 (by simpa [val_prime_eq_norm vc] using p4 (k + i) 1)
      have uk' : IsLocalLevelParameter T ζ ϱ τ W (k + i) u' := by
        obtain ⟨-, km, a, b, g⟩ := uk
        have m' : u' ∈ R := hu ▸ add_mem (one_mem _) (rs _ (sub_mem (pow_mem (add_mem (one_mem _) (rs _ (sub_mem (hR.1 a) (one_mem _)))) p) (one_mem _)))
        have u0 := pow_ne_zero p (v.ne_zero_iff.1 (v1 ▸ one_ne_zero))
        refine ⟨by omega, ?_, hR.2 m', hR.2 ?_, ?_⟩
        · rw [hu, add_sub_cancel_left, smul_inv_smul₀ (ρl _).1, add_sub_cancel]
          refine ⟨pow_ne_zero _ km.1, fun d => ?_⟩
          rw [map_pow, show T.af d (1 + ϱ (k + i + 1) • (u - 1)) = ζ (k + i + 1) ^ PadicInt.appr _ (k + i + 1) • _ from km.2 d, smul_pow, pow_right_comm, (z _).2,
            ← pow_appr_eq_pow_of_toZModPow_eq (z _).1.pow_eq_one ((PadicInt.cast_toZModPow (k + i) _ (k + i).le_succ _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p (k + i).le_succ) _))]
          rfl
        · have := mul_mem (pow_mem (hR.1 b) p) ((ra _ (mul_mem (pow_mem (hR.1 b) p) (sub_mem m' (pow_mem (hR.1 a) p)))).2 (val_mul_lt_of_le_one_of_lt (by simp [v1]) (e1.trans_lt t2)))
          rwa [inv_pow, mul_sub, inv_mul_cancel₀ u0, add_sub_cancel, mul_inv, mul_inv_cancel_left₀ (inv_ne_zero u0)] at this
        · rw [← sub_add_sub_cancel _ (u ^ p)]
          refine W.valuation.map_add_lt (a0_lt co.1.1 (e1.trans_lt t2)) ?_
          rw [← geom_sum_mul, map_mul]
          exact (mul_le_of_le_one_left' ((W.W.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem (by simpa using add_mem ((W.W.valuation_le_one_iff _).1 g.le) (one_mem W.W)) _))).trans_lt g
      obtain ⟨y, my, G, ey, hy, vG, q⟩ := ih _ uk'
      obtain ⟨s1, s2, s3, -⟩ := η1 i
      obtain ⟨G1, G2⟩ := gm my ey (pow_ne_zero p s2) hy
      obtain ⟨-, sm, -, rw, -, pf, -⟩ := lv _ _ uk
      have sm' := (lv _ _ uk').2.1
      obtain ⟨b, mb, vb, b1, b2⟩ := exists_approx_pth_root_level_up na vc Y.odd sm' sm fixedField_level_le_succ₂ t1 t2 e1 e2 G2 vG
      obtain ⟨a, ma, la, h⟩ := pf b mb
      obtain ⟨va, a1, a2⟩ := A.P.val_sub_pow_le_of_nearly_regular_root na vc t1 t2 co.1.1 sm rc rw G1 (fixedField_level_le_succ₂ G2) mb vb b1 ma la h
      obtain ⟨x1, x2⟩ := abv_kummer_normal_form_sub_lt_one na vc s2 s3 s1 va ((mul_le_mul_of_nonneg_right a2 (by positivity)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ t0]; exact mul_lt_mul_of_pos_left (ηb i) (by rw [val_prime_eq_norm vc]; simpa using hp.out.ne_zero)))
      have q1 : y / (1 + η i • a) ∈ R := div_eq_mul_inv y _ ▸ mul_mem my ((ra _ (rs _ ma)).2 x1)
      have q2 : ∀ d ∈ CyclicTowerLevel₂ τ (k + (i + 1)), T.af d (y / (1 + η i • a)) = ζ 1 ^ (((cj T₀ - 1) ^ n) (e k) d).appr 1 • (y / (1 + η i • a)) := fun d o => by
        rw [map_div₀, ey d (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (k + i).le_succ) o), map_add, map_one, padicTower_action_smul, (padicTower_mem_fixedField_iff T _ a).1 la d o, smul_div_assoc]
      rw [← hy, ← div_pow] at x2
      have o := pow_ne_zero p (η1 (i + 1)).2.1
      have r3 := (add_sub_cancel 1 ((y / (1 + η i • a)) ^ p)).symm
      rw [← smul_inv_smul₀ o (_ - _)] at r3
      refine ⟨_, q1, _, q2, r3, le x2 va, tr ?_ q⟩
      rw [← add_assoc, pow_succ', pow_mul]
      exact pw _ (tr (pw p (abv_deriv_div_sub_deriv_div_lt_one sm (gm q1 q2 o r3).2 mb (tr x2 (v.map_sub b a ▸ a1))) ((deriv_div_deriv_mem_and_abv_le sm mb).2.trans vb)) b2) ((deriv_div_deriv_mem_and_abv_le sm' G2).2.trans vG)
    | zero =>
      intro u uk
      obtain ⟨⟨u2, u1, -⟩, sm, -, rw, un, pf, ku⟩ := lv k u uk
      have g1 := (c2 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ _ r0 r1 r2 mx vm ld τ1 u k uk.1 uk.2.1 sm.1.2.1 u1).2
      let E : ∀ l, CyclicTowerLevel₂ τ l →* Multiplicative ℤ_[p] := fun l => .mk' (fun d => ofAdd (e l d)) fun a b => (nc l).1.2 _ a.2 _ b.2
      have cE : ∀ l, Continuous (E l) := fun l => continuous_ofAdd.comp (nc l).1.1.domRestrict
      have : ∀ l, ∃ f φ, (l = k → f = u) ∧ (l ≠ 0 → IsLocalLevelParameter T ζ ϱ τ W l f ∧ φ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ l) ∧ IsLocalLeadApproximation T v D ζ (E l) (φ * D f / (1 + ϱ l • (f - 1))) 1) := fun l => by
        by_cases o : l = 0
        · exact ⟨u, 0, fun _ => rfl, (· o |>.elim)⟩
        obtain ⟨f, f1, f2⟩ : ∃ f, (l = k → f = u) ∧ IsLocalLevelParameter T ζ ϱ τ W l f := (em (l = k)).elim (fun h => ⟨u, fun _ => rfl, h ▸ uk⟩) fun h => (k3 l o).1.imp fun _ g => ⟨(h · |>.elim), g⟩
        obtain ⟨-, sm, -, -, -, -, ku⟩ := lv l _ f2
        obtain ⟨⟨y, a⟩, b⟩ := ku (E l) (l + 1) (cE l)
        refine ⟨f, _, f1, fun _ => ⟨f2, mul_mem (div_mem (add_mem (one_mem _) ((fx _ _ _).smul_mem (x := ϱ l) (sub_mem sm.1.1 (one_mem _)))) (sm.2.2.2.2 _ sm.1.1).1) (mul_mem (pow_mem (_root_.natCast_mem _ p) (l + 1)) (b y a).1), ?_⟩⟩
        convert (b y a).2 1 (by
          rw [pow_succ', mul_assoc, mul_comm]
          exact val_mul_lt_of_le_one_of_lt ((mul_le_iff_le_one_left (norm_pos_iff.2 (ρl l).1)).1 (((k3 l o).2 _ f2).2.2.1.trans_le (ρl l).2.2)) vp) using 1
        have := sm.2.2.2.1
        have g := f2.2.1.1
        generalize 1 + ϱ l • (f - 1) = t at g
        field
      choose f φ f1 hφ using this
      obtain ⟨ψ, -, vψ, eψ, -, -, g3⟩ := lf f φ (fun l o => ⟨(hφ l o).1.2.1, (lv l _ (hφ l o).1).2.1.1.2.1, (lv l _ (hφ l o).1).1.2.1, (hφ l o).2.1, E l, fun _ => rfl, (hφ l o).2.2⟩) k uk.1
      replace g3 := g3 n n1
      rw [κ7] at g3
      obtain ⟨-, φ1, φ2⟩ := hφ k uk.1
      rw [f1 k rfl] at g3 φ2
      have u0 : 1 + ϱ k • (u - 1) ≠ 0 := uk.2.1.1
      have d0 := sm.2.2.2.1
      have d1 : 1 ≤ ‖ϱ k‖ ^ (𝓃 + 1) * v (D u) := by
        have := ((k3 k uk.1).2 _ uk).2.2.1.ge.trans ((mul_le_of_le_one_right (v.nonneg _) (ρl k).2.1.le).trans ((v.map_mul _ _).trans_le (mul_le_mul_of_nonneg_right (((map_pow v _ _).trans_le (pow_le_of_le_one (v.nonneg _) vp.le uk.1)).trans ((val_prime_eq_norm vc).trans_le p3.le)) (v.nonneg _))))
        rw [pow_succ', mul_assoc] at this
        exact (le_of_mul_le_mul_left ((mul_one _).trans_le this) ρ0).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ρ0.le (ρl k).2.2 _) (v.nonneg _))
      have ψ1 : ψ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := by rw [← inv_smul_smul₀ (pow_ne_zero (𝓃 + 1) ϱ0) ψ, ← eψ]; exact (fx _ _ _).smul_mem φ1
      replace g1 := fun a b => g1 a b 0 (by omega)
      simp only [pow_zero, pow_one, Nat.sub_zero, ← hϖ] at g1
      have th : ∀ {a}, a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) → dh T D (ϱ k) u a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ v (dh T D (ϱ k) u a) ≤ v a := fun m => by
        rw [dh, mul_div_assoc, map_mul, u1, one_mul]
        exact ⟨mul_mem (add_mem (one_mem _) ((fx _ _ _).smul_mem (sub_mem sm.1.1 (one_mem _)))) (deriv_div_deriv_mem_and_abv_le sm m).1, (deriv_div_deriv_mem_and_abv_le sm m).2⟩
      have ts : ∀ {a b}, a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) → b ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) → v (a - b) < 1 → v (dh T D (ϱ k) u a - dh T D (ϱ k) u b) < 1 := fun a b h => by
        have := (th (sub_mem a b)).2.trans_lt h
        rwa [dh, map_sub, mul_sub, sub_div] at this
      have cm : ∀ d ∈ CyclicTowerLevel₂ τ k, T₀⁻¹ * d * T₀ ∈ CyclicTowerLevel₂ τ k := fun d o => mem_iff_toZModPow_eq_zero.2 (by simpa using mem_iff_toZModPow_eq_zero.1 o)
      have mφ : ∀ n, (dh T D (ϱ k) u)^[n] ψ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := fun n => Function.Iterate.rec (· ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) ψ1 (fun _ b => (th b).1) n
      have J : ∀ n, ∃ y ∈ R, ∃ G, y⁻¹ ∈ R ∧ (∀ d ∈ CyclicTowerLevel₂ τ k, T.af d y = ζ 1 ^ (((cj T₀ - 1) ^ n) (e k) d).appr 1 • y) ∧ y ^ p = 1 + (ϖ ^ n * ϱ k ^ (𝓃 + 1)) • G ∧ v G ≤ 1 ∧ v (dh T D (ϱ k) u G - (dh T D (ϱ k) u)^[n] ψ) < 1 := fun n => by
        have r : ∀ y ∈ R, y⁻¹ ∈ R → T.af T₀ y / y ∈ R ∧ (T.af T₀ y / y)⁻¹ ∈ R := fun y a b => by
          rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, ← map_inv₀]
          exact ⟨mul_mem ((ra y a).1 _) b, mul_mem a ((ra _ b).1 _)⟩
        induction n with
        | zero =>
          obtain ⟨⟨y, y0, a⟩, b⟩ := ku (E k) 1 (cE k)
          obtain ⟨g, mg, g0, r1, r2⟩ := un y y0 (pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one (ε := fun d => (e k d).appr 1) fun d o => a ⟨d, o⟩)
          have km : Km T ζ (E k) 1 (g * y) := ⟨mul_ne_zero g0 y0, fun d => by rw [map_mul, a, (padicTower_mem_fixedField_iff T _ g).1 mg d d.2, mul_smul_comm]⟩
          generalize g * y = y at r1 r2 km
          obtain ⟨y, r1, r2, km, y1⟩ : ∃ y ∈ R, y⁻¹ ∈ R ∧ Km T ζ (E k) 1 y ∧ v (y ^ p) = 1 := (exists_smul_absoluteValue_eq_one vc sm km.1 (pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one (ε := fun d => (e k d).appr 1) fun d o => km.2 ⟨d, o⟩)).elim fun t o =>
            ⟨t • y, rs _ r1, by rw [smul_inv₀]; exact rs _ r2, ⟨v.ne_zero_iff.1 (o ▸ one_ne_zero), fun d => by rw [padicTower_action_smul, km.2, smul_comm]⟩, by rw [map_pow, o, one_pow]⟩
          have ey : ∀ d ∈ CyclicTowerLevel₂ τ k, T.af d y = ζ 1 ^ (e k d).appr 1 • y := fun d o => km.2 ⟨d, o⟩
          have mf := pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one ey
          have f0 := pow_ne_zero p km.1
          have q2 : v (dh T D (ϱ k) u (y ^ p) / y ^ p - φ k) < ‖ϱ k‖ ^ (𝓃 + 1) := by
            obtain ⟨M, a1, a2⟩ := (φ2.2.and ((b y km).2 _ (by rw [pow_one, map_mul, val_prime_eq_norm vc]; exact mul_lt_mul_of_pos_right (p4 k (𝓃 + 1) (by omega)) (v.pos d0))).2).exists
            obtain ⟨w', a3⟩ := (ku (E k) M (cE k)).1
            have := abv_sub_lt_of_lt_of_lt na ((a1 w' a3).trans_le d1) (a2 w' a3)
            rw [← div_lt_iff₀ (v.pos d0), ← map_div₀, ← one_mul (v _), ← u1, ← map_mul] at this
            refine lt_of_eq_of_lt (congrArg v ?_) this
            have := km.1
            rw [sub_sub_sub_cancel_left, dh, D.leibniz_pow, ← pow_sub_one_mul hp.out.ne_zero y]
            generalize 1 + ϱ k • (u - 1) = t at u0
            simp only [smul_eq_mul, nsmul_eq_mul]
            field
          have t0 : v p < ‖ϱ k‖ ^ (𝓃 + 1) := val_prime_eq_norm vc ▸ p4 k _ (by omega)
          have ε0 := pow_ne_zero (𝓃 + 1) ϱ0
          obtain ⟨b, mb, vb, b1⟩ := exists_pth_power_approx_of_small_derivative na vc Y.odd sm mf y1.le t0.le (by
            have := abv_add_le_of_le_of_le na q2.le ((congrArg v eψ).trans_le ((abv_smul_eq_norm_mul vc _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) vψ).trans_eq (norm_pow _ _))))
            rwa [sub_add_cancel, map_div₀, y1, div_one, dh, mul_div_assoc, map_mul, u1, one_mul] at this)
          obtain ⟨a, ma, la, h⟩ := pf b mb
          obtain ⟨-, -, a2⟩ := A.P.val_sub_pow_le_of_nearly_regular_root na vc t0.le ϱ4 co.1.1 sm rc rw (pow_mem r1 p) mf mb vb b1 ma la h
          have a3 : v (a ^ p) = 1 := (abv_eq_of_abv_sub_lt₂ na ((v.map_sub _ _).trans_lt (a2.trans_lt (ϱ4.trans_eq y1.symm)))).trans y1
          have a4 := v.ne_zero_iff.1 (a3 ▸ one_ne_zero)
          have a0 := ne_zero_pow hp.out.ne_zero a4
          have a5 : a⁻¹ ∈ R := by
            have := mul_mem (mul_mem (pow_mem ma (p - 1)) (pow_mem r2 p)) ((ra _ (mul_mem (pow_mem r2 p) (sub_mem (pow_mem ma p) (pow_mem r1 p)))).2 (by rw [map_mul, inv_pow, map_inv₀, y1, inv_one, one_mul, v.map_sub]; exact a2.trans_lt ϱ4))
            rwa [inv_pow, mul_sub, inv_mul_cancel₀ f0, add_sub_cancel, mul_inv, mul_assoc, mul_inv_cancel_left₀ (inv_ne_zero f0), ← pow_sub_one_mul hp.out.ne_zero a, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ a0)] at this
          have a6 : v (y ^ p / a ^ p - 1) ≤ ‖ϱ k‖ ^ (𝓃 + 1) := by rwa [div_sub_one a4, map_div₀, a3, div_one]
          refine ⟨y / a, div_eq_mul_inv y a ▸ mul_mem r1 a5, (ϱ k ^ (𝓃 + 1))⁻¹ • (y ^ p / a ^ p - 1), by rw [inv_div, div_eq_mul_inv]; exact mul_mem ma r2, fun d o => by rw [map_div₀, ey d o, (padicTower_mem_fixedField_iff T _ a).1 la d o, smul_div_assoc]; rfl,
            by rw [pow_zero, one_mul, smul_inv_smul₀ ε0, add_sub_cancel, div_pow], by rwa [abv_smul_eq_norm_mul vc, norm_inv, norm_pow, inv_mul_le_one₀ (by positivity)], ?_⟩
          have := derivation_mul_div_mul_eq_add D (div_ne_zero f0 a4) a4
          rw [div_mul_cancel₀ _ a4, g2_dp D a0, ← sub_eq_iff_eq_add, eq_div_iff (div_ne_zero f0 a4)] at this
          rw [show _ - _ = (ϱ k ^ (𝓃 + 1))⁻¹ • (y ^ p / a ^ p * (dh T D (ϱ k) u (y ^ p) / y ^ p - φ k - dh T D (ϱ k) u a / a * p)) + ψ * (y ^ p / a ^ p - 1) by
            have t4 := (map_ne_zero (algebraMap _ T.KK)).2 ε0
            rw [Function.iterate_zero_apply, dh, dh, dh, D.map_smul, map_sub, D.map_one_eq_zero, ← this, eψ]
            generalize 1 + ϱ k • (u - 1) = t, y ^ p / a ^ p = s
            simp only [Algebra.smul_def, map_inv₀]
            field]
          refine abv_add_lt_of_lt_of_lt na ?_ (val_mul_lt_of_le_one_of_lt vψ (a6.trans_lt ϱ4))
          rw [abv_smul_eq_norm_mul vc, norm_inv, norm_pow, inv_mul_lt_one₀ (by positivity), map_mul, map_div₀, y1, a3, div_one, one_mul]
          exact abv_sub_lt_of_lt_of_lt na q2 (val_mul_lt_of_le_one_of_lt ((map_div₀ v _ _).trans_le (div_le_one_of_le₀ (th la).2 (v.nonneg _))) t0)
        | succ n ih =>
          obtain ⟨y, r1, G, r2, ey, hy, vG, q⟩ := ih
          have G2 := (gm r1 ey (w9 n) hy).2
          have x1 : v ((ϖ ^ n * ϱ k ^ (𝓃 + 1)) • G) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt vG (vc _ ▸ w3 n)
          have x2 : v (y ^ p) = 1 := (abv_eq_of_abv_sub_lt₂ na (by simpa [hy] using x1)).trans v.map_one
          have f0 := v.ne_zero_iff.1 (x2 ▸ one_ne_zero)
          have x3 := (th G2).2.trans vG
          have x4 := tr (val_inv_smul_div_sub_div_lt_one vc w0 w6 ((g1 _ G2).trans (mul_le_mul_of_nonneg_left (vG.trans x2.ge) (sq_nonneg _)))) (c := dh T D (ϱ k) u G) (by
            rw [div_sub' f0, map_div₀, x2, div_one, hy, add_mul, one_mul, sub_add_cancel_left, v.map_neg, mul_comm]; exact val_mul_lt_of_le_one_of_lt x3 x1)
          rw [pow_succ' (cj T₀ - 1), Function.iterate_succ_apply' (dh T D (ϱ k) u)]
          refine ⟨_, (r y r1 r2).1, _, (r y r1 r2).2, action_action_div_eq_root_pow_smul (z 1).1.pow_eq_one T₀ cm ey, ?_, le x4 x3, ts (div_mem ((fx _ _ _).smul_mem (sub_mem ((padicTower_mem_fixedField_iff T _ _).2 fun d o => by
            have := congrArg (T.af T₀) ((padicTower_mem_fixedField_iff T _ G).1 G2 _ (cm d o))
            rwa [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply] at this) G2)) (pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one ey)) (mφ n) (tr x4 q)⟩
          rw [← smul_div_assoc, pow_succ ϖ n, mul_right_comm, mul_smul _ ϖ, smul_inv_smul₀ w0, div_pow, ← map_pow, one_add_div f0, hy, map_add, map_one, padicTower_action_smul, smul_sub, add_add_sub_cancel]
      obtain ⟨y, r1, G, -, ey, hy, vG, q⟩ := J n
      have G2 := (gm r1 ey (w9 n) hy).2
      refine ⟨y, r1, G, ey, η0 ▸ hy, vG, tr (pw _ (tr ?_ q) (le ((v.map_sub _ _).trans_lt q) ((th G2).2.trans vG))) g3⟩
      rw [dh, mul_div_assoc, add_mul, one_mul, sub_add_cancel_left, v.map_neg, mul_comm]
      exact val_mul_lt_of_le_one_of_lt ((deriv_div_deriv_mem_and_abv_le sm G2).2.trans vG) u2
  obtain ⟨y, my, G, ey, hy, vG, q⟩ := I _ u uk
  obtain ⟨G1, G2⟩ := gm my ey (pow_ne_zero p (η1 _).2.1) hy
  obtain ⟨-, sm, d1, -⟩ := lv _ _ uk
  obtain ⟨-, -, -, q3, -, q5⟩ := (k3 _ uk.1).2 u uk
  obtain ⟨a, a1, a2, -, a3⟩ := q5 _ (hR.2 (rs c G1)) fun d o => (padicTower_mem_fixedField_iff T _ _).1 ((fx _ _ _).smul_mem G2) d o.2
  have vG' : v (c • G) ≤ ‖c‖ := abv_smul_eq_norm_mul vc c G ▸ mul_le_of_le_one_right (norm_nonneg c) vG
  have zs : ∀ {w}, IsLocalDiscPoint T W w → ∀ (c : Qb p) {a}, a ∈ R → w (c • a) = c • w a := fun h c a b => by rw [Algebra.smul_def, (h.2.1 _ (hR.2 (rc c)) _ (hR.2 b)).2, h.1, Algebra.smul_def]; rfl
  refine ⟨y, Pi.single 0 1, a, ⟨hR.2 my, fun d o => ey d o.2, nc' ▸ c1, fun n => ⟨nc' ▸ (a2.2 ⟨n, rfl⟩).trans vG', by cases n <;> simp⟩, by simp, ?_, fun w A pc h => ?_⟩, fun t => ?_⟩
  · rwa [le_antisymm (adjoin_le_iff.2 (Set.union_subset (by rintro _ ⟨_ | n, rfl⟩ <;> simp) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)]
  · have o : w 1 = 1 := by simpa [PadicComplex.coe_eq] using pc.1.1 1
    have r : ∀ n, w (y ^ n) = w y ^ n := fun n => by
      induction n with
      | zero => simpa
      | succ n e => rw [pow_succ, pow_succ, (pc.1.2.1 _ (hR.2 (pow_mem my n)) _ (hR.2 my)).2, e]
    rw [tsum_eq_single 0 fun n o => by simp [o]] at h
    rw [(a3 w pc).1.tsum_eq]
    refine val_pow_sub_self_sub_lt_one_of_one_add_smul_pow (v := NormedField.toAbsoluteValue ℂ_[p]) IsUltrametricDist.norm_add_le_max (PadicComplex.norm_extends p) z1 ?_
      ((mul_le_mul_of_nonneg_left ((((pt p Y T v D x ζ O na vc sx dx vi iv z W s co).2.2.2 w pc.1).1 _ (hR.2 (rs c G1))).trans vG') l0.le).trans_lt c4)
    rw [← zs pc.1 _ (rs c G1), smul_smul, hc, mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 l0)), show 1 + w _ = w (y ^ p) by rw [hy, (pc.1.2.1 _ (hR.2 (one_mem R)) _ (hR.2 (rs _ G1))).1, o], r, h]
    simp [Algebra.smul_def, PadicComplex.coe_eq]
  have B2 := deriv_div_deriv_mem_and_abv_le sm G2
  have A1 := tr (b := algebraMap _ _ ω ^ p ^ (k + (i + 1)) + (u - 1) ^ p ^ (k + (i + 1))) (c := S) (by
    rw [← sub_sub]; exact (abv_add_pow_prime_pow_sub_le na ((vc ω).trans_le ω1.le) (abv_sub_le_of_le_of_le na sm.1.2.1 v.map_one.le) _).trans_lt vp) (by convert uq using 2; rw [hs, map_pow]; ring)
  have mA : algebraMap _ _ ω + (u - 1) ∈ R := add_mem (rc ω) (sub_mem (hR.1 uk.2.2.1) (one_mem _))
  have lA := add_mem ((fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + (i + 1)))).algebraMap_mem ω) (sub_mem sm.1.1 (one_mem _))
  generalize k + (i + 1) = j at *
  have A3 : v (algebraMap _ _ ω + (u - 1)) ≤ 1 := abv_add_le_of_le_of_le na ((vc ω).trans_le ω1.le) (abv_sub_le_of_le_of_le na sm.1.2.1 v.map_one.le)
  have hB := abv_sub_lt_one_of_prime_pow_sub_lt_one na vc (B2.2.trans vG) ((integralElementsSubring₂ na).mul_mem ((vc κ).trans_le κ1.le) (pow_mem A3 (𝓃 - n))) (n := j) (tr q (by
    rw [mul_pow, ← map_pow, κ2, pow_right_comm, Algebra.smul_def, ← mul_sub, map_mul, vc, κ5, one_mul, v.map_sub]; exact pw _ A1 vS.le))
  obtain ⟨b, -, b2, -, b4⟩ := q5 _ (hR.2 (sub_mem (d1 G G1) (mul_mem (rc κ) (pow_mem mA (𝓃 - n))))) fun d o => (padicTower_mem_fixedField_iff T _ _).1 (sub_mem B2.1 (mul_mem (_root_.algebraMap_mem _ κ) (pow_mem lA _))) d o.2
  have c0 := norm_pos_iff.1 (one_pos.trans c1)
  have := congrFun (coeff_eq_of_hasSum_eq_on_unit_disc₂ (p := p) (c := fun m => (c : ℂ_[p]) * (b m + κ * (PowerCoeff ω (𝓃 - n) m : ℂ_[p]))) (d := fun m => ((m + 1 : ℕ) : ℂ_[p]) * a (m + 1)) fun x l => by
    obtain ⟨g, pc, h⟩ := (q3 (1 + x)).1 (by simpa using l)
    have s1 := (b4 g pc).1
    have s2 := (a3 g pc).2
    let f : R →+* ℂ_[p] := ⟨⟨⟨fun a => g a, by simpa [PadicComplex.coe_eq] using pc.1.1 1⟩, fun a b => (pc.1.2.1 _ (hR.2 a.2) _ (hR.2 b.2)).2⟩, by simpa [PadicComplex.coe_eq] using pc.1.1 0,
      fun a b => (pc.1.2.1 _ (hR.2 a.2) _ (hR.2 b.2)).1⟩
    have f1 : f ⟨_, mA⟩ = ω + x := (map_add f ⟨_, rc ω⟩ (⟨u, hR.1 uk.2.2.1⟩ - 1)).trans (by rw [map_sub, map_one, show f ⟨u, _⟩ = 1 + x from h, add_sub_cancel_left]; exact congrArg (· + x) (pc.1.1 ω))
    rw [show g (D G / D u - algebraMap _ _ κ * (algebraMap _ _ ω + (u - 1)) ^ (𝓃 - n)) = g (D G / D u) - κ * (ω + x) ^ (𝓃 - n) from (f.map_sub ⟨_, d1 G G1⟩ (⟨_, rc κ⟩ * (⟨_, mA⟩ : R) ^ (𝓃 - n))).trans (by rw [map_mul, map_pow, f1]; exact congrArg (_ - · * _) (pc.1.1 κ))] at s1
    rw [D.map_smul, smul_div_assoc, zs pc.1 _ (d1 G G1), Algebra.smul_def] at s2
    rw [h, add_sub_cancel_left] at s1 s2
    refine ⟨_, ?_, s2⟩
    have := (s1.add ((hasSum_powerCoeff_mul_pow ω (𝓃 - n) x).mul_left (κ : ℂ_[p]))).mul_left (c : ℂ_[p])
    rw [sub_add_cancel] at this
    simp only [mul_assoc, add_mul]
    rw [← PadicComplex.coe_eq]
    exact this) t
  have κ0 := norm_ne_zero_iff.1 (κ1 ▸ one_ne_zero)
  rw [show (t + 1) * a (t + 1) = c * (b t + κ * PowerCoeff ω (𝓃 - n) t) from (algebraMap _ ℂ_[p]).injective (by simpa [PadicComplex.coe_eq] using this.symm),
    show ∀ y, c * (b t + κ * y) / (c * κ) - y = b t / κ from fun y => by field, norm_div, κ1, div_one]
  exact (b2.2 ⟨t, rfl⟩).trans_lt hB
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
