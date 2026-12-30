import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.L
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.R Multiplicative
open ProPGrothendieck.CurveTowers.C (c5_ad val_sub_le_of_le val_add_lt_of_lt pow_prime_pow_add_of_compatible_roots inv_prime_lt_one₄ c5_le1 c5_pol ultrametric_norm_add_le₃ norm_sub_le_of_norm_le_of_norm_le norm_mul_le_right_of_norm_le_one norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_sub_sum_range_le_of_hasSum norm_add_pow_sub_pow_sub_pow_le exists_teichmuller_norm_sub_lt_one)
open IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {κ σ : ℝ} {𝓃 : ℕ}
theorem norm_coeff_sub_mul_taylor_lt_one {c : ℕ → Qb p} {ω a : Qb p} {j : ℕ} (c1 : ∀ n, ‖c n‖ ≤ 1) (o : ‖ω‖ = 1) (a1 : ‖a‖ = 1) (k : κ < 1) (k0 : (p : ℝ)⁻¹ ≤ κ) (h : ∀ x : ℂ_[p], ‖x‖ < 1 → ∃ ψ s : ℂ_[p],
    HasSum (fun n => c n * x ^ n) ψ ∧ ‖ψ‖ ≤ 1 ∧ ‖s‖ ≤ 1 ∧ ‖x ^ p ^ j - s‖ ≤ κ ∧ ‖ψ ^ p ^ j - a ^ p ^ j * (ω ^ p ^ j + s) ^ 𝓃‖ ≤ κ) (n : ℕ) : ‖c n - a * PowerCoeff ω 𝓃 n‖ < 1 := by
  have κ0 : 0 ≤ κ := le_trans (by positivity) k0
  have q0 : p ^ j ≠ 0 := NeZero.ne _
  rw [← PadicComplex.norm_extends]
  refine norm_coeff_lt_one_of_small_values (a := fun n => ((c n - a * PowerCoeff ω 𝓃 n : Qb p) : ℂ_[p])) (Real.rpow_lt_one κ0 k (inv_pos.2 (Nat.cast_pos.2 q0.bot_lt))) (fun n => by
    rw [PadicComplex.norm_extends]; exact r2_sub (c1 n) (r2_mul a1.le (norm_powerCoeff_le_one o 𝓃 n))) (fun x x1 => ?_) n
  obtain ⟨ψ, s, s1, s2, s3, s4, s5⟩ := h x x1
  refine ⟨_, by simpa only [PadicComplex.coe_eq, map_sub, map_mul, sub_mul, mul_assoc] using s1.sub ((hasSum_powerCoeff_mul_pow ω 𝓃 x).mul_left (a : ℂ_[p])), le_of_pow_le_pow_left₀ q0 (by positivity) ?_⟩
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq] at o a1
  simp only [PadicComplex.coe_eq] at s5
  rw [Real.rpow_inv_natCast_pow κ0 q0]
  refine padicComplex_norm_sub_pow_le s2 ((norm_mul_le_right_of_norm_le_one a1.le).trans (norm_pow_le_one_of_norm_le_one₃ (ultrametric_norm_add_le₃ o.le x1.le) _)) k0 (le_of_eq_of_le (congrArg norm ?_) (norm_sub_le_of_norm_le_of_norm_le s5 ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ a1.le (p ^ j))).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ (ultrametric_norm_add_le₃ o.le x1.le) (p ^ j)) (ultrametric_norm_add_le₃ (norm_pow_le_one_of_norm_le_one₃ o.le (p ^ j)) s3) 𝓃).trans (le_of_eq_of_le (by congr 1; ring) (ultrametric_norm_add_le₃ ((norm_add_pow_sub_pow_sub_pow_le o.le x1.le j).trans (by simpa using k0)) s4))))))
  rw [mul_pow, pow_right_comm _ 𝓃]; ring
theorem norm_sub_mul_taylor_lt_one_of_prime_pow {c c' ω a : Qb p} {N n : ℕ} (o : ‖ω‖ = 1) (a1 : ‖a‖ = 1) (c1 : ‖c'‖ ≤ 1) (h : ‖c' ^ p ^ N - c‖ < 1) (k : ‖c - a ^ p ^ N * PowerCoeff (ω ^ p ^ N) 𝓃 n‖ < 1) : ‖c' - a * PowerCoeff ω 𝓃 n‖ < 1 := by
  have e : ‖PowerCoeff ω 𝓃 n ^ p ^ N - PowerCoeff (ω ^ p ^ N) 𝓃 n‖ < 1 := by
    rw [powerCoeff_eq_choose_mul_pow, powerCoeff_eq_choose_mul_pow, mul_pow, pow_right_comm, ← sub_mul, norm_mul, norm_pow, norm_pow, o, one_pow, one_pow, mul_one]
    exact (fermat_norm_intCast_pow_prime_pow_sub_le _ _).trans_lt inv_prime_lt_one₄
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((norm_sub_pow_prime_pow_le (N := N) c1 (r2_mul a1.le (norm_powerCoeff_le_one o 𝓃 n)) (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt inv_prime_lt_one₄ ((norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt h k) ((r2_mul le_rfl (b := a ^ p ^ N) (by simp [a1])).trans_lt e)).trans_eq' (congrArg _ (by rw [mul_pow]; ring)))))
theorem norm_div_cyclotomic_prod_sub_one_le_pow {ζ : ℕ → Qb p} {b : ℕ} (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (σ0 : 0 < σ) (σ1 : σ < 1) (σb : σ ^ p ^ b = (p : ℝ)⁻¹) (p2 : p ≠ 2) {β ϱ ϱ₁ : Qb p} {j m i J D k : ℕ} (lj : j ≤ b) (lm : m < b) (li : i < b) (l : k + p ≤ p ^ j) (l' : k * 2 ≤ p ^ j) (r1 : ‖ϱ‖ ≤ 1) (r2 : σ ≤ ‖ϱ‖) (k0 : k ≠ 0)
    (hβ : ‖β ^ p ^ (b - j) - (ζ j - 1)‖ ≤ (p : ℝ)⁻¹) (hϱ : ‖ϱ₁ ^ p ^ (b - j) - ϱ ^ p ^ (b - j)‖ ≤ (p : ℝ)⁻¹) :
    ‖β ^ (J * p ^ m + D * p ^ i) * ϱ₁ ^ 𝓃 / ((ζ (b - m) - 1) ^ J * (ζ (b - i) - 1) ^ D * ϱ ^ 𝓃) - 1‖ ≤ σ ^ k := by
  have ε1 := pow_lt_one₀ σ0.le σ1 k0
  have mo {a c : ℕ} (h : a ≤ c) : σ ^ c ≤ σ ^ a := pow_le_pow_of_le_one σ0.le σ1.le h
  have p3 : 2 ≤ p - 1 := by have := hp.out.two_le; omega
  have lo {m : ℕ} (l : m < b) : σ ^ p ^ (m + 1) ≤ ‖ζ (b - m) - 1‖ ^ 2 := norm_rootOfUnity_sub_one_pow_eq hz σ0 σb l ▸ pow_le_pow_of_le_one (norm_nonneg _) (norm_rootOfUnity_eq_one_sub_one_le hz _).2 p3
  have ne {m : ℕ} (l : m < b) : ζ (b - m) - 1 ≠ 0 := fun e => (lo l).not_gt (by rw [e]; simpa using pow_pos σ0 _)
  have fq {m : ℕ} (l : m ≤ b) : ‖(ζ b - 1) ^ p ^ m - (ζ (b - m) - 1)‖ ≤ (p : ℝ)⁻¹ := by
    have := pow_prime_pow_add_of_compatible_roots (fun n => (hz n).2) (b - m) m
    rw [Nat.sub_add_cancel l] at this
    exact this ▸ norm_sub_one_pow_sub_le_inv (norm_rootOfUnity_eq_one_sub_one_le hz b).1.le m
  have a1 {m : ℕ} (l : m < b) : ‖(ζ b - 1) ^ p ^ m / (ζ (b - m) - 1) - 1‖ ≤ σ ^ k := norm_div_sub_one_le (ne l) ((fq l.le).trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [← σb, mul_pow, sq, ← pow_mul]
    exact mul_le_mul (mo (l'.trans (Nat.pow_le_pow_right hp.out.pos lj))) ((mo (Nat.pow_le_pow_right hp.out.pos l)).trans (lo l)) (by positivity) (by positivity))))
  have a2 {x y : Qb p} (y1 : ‖y‖ ≤ 1) (y2 : σ ^ p ≤ ‖y‖) (h : ‖x ^ p ^ (b - j) - y ^ p ^ (b - j)‖ ≤ (p : ℝ)⁻¹) : ‖x / y - 1‖ ≤ σ ^ k := by
    have := norm_sub_pow_prime_pow_le (c5_le1 (NeZero.ne _) (h.trans inv_prime_lt_one₄.le) ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) y1))) y1 le_rfl h
    rw [← σb, ← Nat.add_sub_cancel' lj, pow_add, pow_mul, Nat.add_sub_cancel_left] at this
    refine norm_div_sub_one_le (norm_pos_iff.1 ((pow_pos σ0 _).trans_le y2)) ((le_of_pow_le_pow_left₀ (NeZero.ne _) (by positivity) this).trans ((mo l).trans ?_))
    rw [pow_add]
    gcongr
  have b0 := lo (Nat.zero_lt_of_lt lm)
  have b1 := ne (Nat.zero_lt_of_lt lm)
  rw [Nat.sub_zero] at b0 b1
  have a3 := a2 (x := β) (norm_rootOfUnity_eq_one_sub_one_le hz b).2 (le_trans (by simp) (b0.trans (pow_le_of_le_one (norm_nonneg _) (norm_rootOfUnity_eq_one_sub_one_le hz b).2 two_ne_zero))) (by
    have := fq (Nat.sub_le b j)
    rw [Nat.sub_sub_self lj, norm_sub_rev] at this
    simpa using (norm_add_le_max _ _).trans (max_le hβ this))
  have a4 := a2 r1 ((pow_le_of_le_one σ0.le σ1.le hp.out.ne_zero).trans r2) hϱ
  convert norm_mul_sub_one_le₂ ε1 (norm_mul_sub_one_le₂ ε1 (norm_pow_sub_one_le₄ ε1 a3 (J * p ^ m + D * p ^ i)) (norm_mul_sub_one_le₂ ε1 (norm_pow_sub_one_le₄ ε1 (a1 lm) J) (norm_pow_sub_one_le₄ ε1 (a1 li) D))) (norm_pow_sub_one_le₄ ε1 a4 𝓃) using 3
  rw [div_pow, div_pow, div_pow, div_mul_div_comm (_ ^ J), ← pow_mul', ← pow_mul', ← pow_add, div_mul_div_cancel₀ (pow_ne_zero _ b1), div_pow, div_mul_div_comm]
end
set_option maxHeartbeats 800000 in
theorem d5_of (ls : AllLocalLayersSmooth) (ku : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (mx : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) (c2 : T.L.C2) (c3 : C3) (d2 : D2) : D5 := by
  intro p hp Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ m r1 r2 r3 mL vm ld t1 S e 𝓃 hm ⟨r4, SL, vS, _, nc, ⟨_, _, q4⟩, ⟨m', mL', le0⟩, κ₀, κ1, lq⟩ W ω c s H E n A C j u hs co on ⟨pn, c1, c8, ξ, g, ⟨e₀, e1, e2⟩, hξ⟩ ⟨uk, k2⟩
  subst hm
  have Ds : D s = D S := by simp [hs]
  have d0 : D S ≠ 0 := v.pos_iff.1 (vm ▸ one_pos)
  have S0 : S ≠ 0 := v.pos_iff.1 (vS ▸ one_pos)
  have wm : W.valuation (D S / D s) = 1 := by rw [Ds, div_self d0, map_one]
  have lv := fun {k U} h => exists_form_near_level_of_tower ls pt mx ky c2 c3 p Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ _ r1 r2 r3 mL vm ld t1 W s co wm r4 k U _ _ h rfl rfl
  obtain ⟨R, eR, sR, dR, zR⟩ := exists_subring_localDiscRegularFunctions pt p Y T v D x ζ O na vc sx dx iv inn hz W s co
  obtain ⟨-, c3⟩ := c3 p Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ _ r1 r2 r3 mL vm ld t1 W s co wm
  have dc := (ls p Y T v D x ζ O na vc sx dx iv inn hz).1
  have ax := exists_isLocalFormApproximation mx ky p Y T v D x ζ H na vc sx dx iv inn hz W s co e₀ e2.1
  replace ku := fun k => (ku p Y T v D x ζ ⊤ na vc sx dx iv inn hz _ x k ld.1 sx).2
  replace ky := fun O l c n => (ky p Y T v D x ζ O na vc sx dx iv inn hz n).1 l c
  let G : ℕ → T.KK × T.KK → Prop := fun k a => k ≠ 0 → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (1 + ϱ k • (a.1 - 1)) ∧ v a.1 ≤ 1 ∧ v (1 + ϱ k • (a.1 - 1)) = 1 ∧
    a.2 ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (a.2 * D a.1 / (1 + ϱ k • (a.1 - 1))) 1
  have gG {k U φ} (h : IsLocalLevelParameter T ζ ϱ τ W k U) (a) (b) : G k (U, φ) := fun _ => ⟨h.2.1, ((c3 k h.1).2 U h).1.le, (lv h).1, a, b⟩
  have up : ∀ {F : ℕ → _} {k a}, (∀ n, G n (F n)) → G k a → ∀ n, G n (Function.update F k a n) := fun {F k a} f g => (Function.forall_update_iff F G).2 ⟨g, fun n _ => f n⟩
  have : ∀ k, ∃ a, G k a := fun k => by
    obtain rfl | o := eq_or_ne k 0
    · exact ⟨1, fun o => (o rfl).elim⟩
    · exact let ⟨_, h⟩ := (c3 k o).1; let ⟨_, a, _, _, b, _⟩ := (lv h).2.2.2.2 _ (nc k).1; ⟨_, gG h a b⟩
  choose F hF using this
  replace d2 := fun (F : ℕ → _) (f : ∀ n, G n (F n)) b o => (d2 p Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ _ r1 r2 r3 mL vm ld t1 (fun k => (F k).1) (fun k => (F k).2) b _ e (p - 1) o nc mL' le0 f).2
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have ip := inv_prime_lt_one₄ (p := p)
  have pp := hp.out.pos
  have := section12_lemma5 T
  obtain ⟨-, -, -, ⟨θ, a1, a2, -⟩, a3⟩ := lv uk
  obtain ⟨φ, φL, ψR, φ1, a3, -⟩ := a3 _ (nc j).1
  have gφ := gG uk φL a3
  have r5 : 0 < ‖ϱ 0‖ := p0.trans_le (r2.trans (pow_le_of_le_one (norm_nonneg _) r1 (NeZero.ne _)))
  have zp := pow_prime_pow_add_of_compatible_roots fun n => (r3 n).1
  have ϱj : ϱ j ^ (p + 𝓃) ≠ 0 := pow_ne_zero _ (ne_zero_pow (NeZero.ne (p ^ j)) (by rw [← zero_add j, zero_add, ← norm_pos_iff]; simpa only [← zp 0 j, zero_add] using r5))
  obtain ⟨ψ₀, ψ, vψ, -, hψ, e3, k1⟩ := lq _ _ (up hF gφ) j uk.1
  replace k1 := k1 0 zero_le_one
  simp only [Function.update_self, Function.iterate_zero_apply, Nat.sub_zero, pow_zero, mul_one] at k1 hψ
  have ψ1 : v ψ ≤ 1 := by simpa only [sub_add_cancel] using c5_ad na e3.le vψ
  replace k1 := val_add_lt_of_lt na ((abv_pow_sub_pow_le_abv_sub₂ na ψ1 vψ (p ^ j)).trans_lt e3) k1
  rw [sub_add_sub_cancel, Algebra.smul_def] at k1
  obtain ⟨-, -, -, b1, -, b2⟩ := (c3 j uk.1).2 u uk
  have rs (c : Qb p) {a} (h : a ∈ R) : c • a ∈ R := ((b1 1).1 (by simp)).elim fun z o => Algebra.smul_def c a ▸ mul_mem ((zR z o.1.1).1.cm c) h
  have it {k U a} (h : IsLocalLevelParameter T ζ ϱ τ W k U) (o : dh T D (ϱ k) U a ∈ LocalDiscRegularFunctions T W) : (dh T D (ϱ k) U)^[p - 1] a ∈ R := by
    rw [show p - 1 = p - 2 + 1 by have := hp.out.two_le; omega, Function.iterate_succ_apply]
    refine Function.Iterate.rec (· ∈ R) ((eR _).1 o) (fun a o => ?_) _
    rw [dh, mul_div_assoc, ← div_mul_div_cancel₀ (b := D s) (Ds ▸ d0)]
    exact mul_mem (add_mem (one_mem _) (rs _ (sub_mem ((eR _).1 h.2.2.1) (one_mem _)))) (mul_mem (dR _ o) ((eR _).1 ((c3 k h.1).2 U h).2.1))
  replace ψR := rs (ϱ j ^ (p + 𝓃))⁻¹ (it uk ψR)
  have ψL := (fx _ _ _).smul_mem (x := (ϱ j ^ (p + 𝓃))⁻¹) ((a2.pow (p - 1)).2 φ φL).1
  rw [Module.End.pow_apply, show ⇑θ = _ from funext a1] at ψL
  rw [hψ, inv_smul_smul₀ ϱj] at ψR ψL
  obtain ⟨cc, fd, ig, -, hc⟩ := b2 _ ((eR _).2 ψR) fun d i => (section12_lemma19 T _ _).1 ψL d i.2
  have cn : ∀ n, ‖cc n‖ ≤ 1 := fun n => (ig.2 ⟨n, rfl⟩).trans ψ1
  clear ig a1 a2 a3 θ
  have c9 : (p : ℝ)⁻¹ ≤ ‖c‖ := c8.trans (pow_le_of_le_one (norm_nonneg _) c1 (by simp))
  have c0 := p0.trans_le c9
  have c0' := norm_pos_iff.1 c0
  obtain ⟨a₀, aR, -, l0⟩ := ax _ (mul_pos c0 p0)
  rw [eR] at aR
  have k3 : v ((c⁻¹ • a₀) ^ p ^ C * S ^ g - (S ^ n - 1) ^ p ^ A) < 1 := by
    have a := isLocalLeadApproximation_unique na (ky H e₀ e2.1) e2 l0 (mul_le_of_le_one_right c0.le ip.le)
    rw [Ds, ← sub_mul, map_mul, vm, mul_one, ← smul_inv_smul₀ c0' a₀, ← smul_sub, absoluteValue_smul_field vc, mul_lt_iff_lt_one_right c0, v.map_sub] at a
    have b := c5_ad na hξ.le (show v ((S ^ n - 1) ^ p ^ A) ≤ 1 by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (val_sub_le_of_le na (by simp [vS]) (by simp)))
    rw [sub_add_cancel, map_mul, map_pow, map_pow, vS, one_pow, mul_one, pow_le_one_iff_of_nonneg (v.nonneg _) (NeZero.ne _)] at b
    refine lt_of_eq_of_lt (congrArg v (by ring)) (val_add_lt_of_lt na hξ (show v (((c⁻¹ • a₀) ^ p ^ C - ξ ^ p ^ C) * S ^ g) < 1 from ?_))
    rw [map_mul, map_pow, vS, one_pow, mul_one]
    exact (abv_pow_sub_pow_le_abv_sub₂ na (by simpa using c5_ad na a.le b) b _).trans_lt a
  have n0 : n ≠ 0 := by rintro rfl; exact pn (dvd_zero p)
  have rt {a : Qb p} {N : ℕ} (N0 : N ≠ 0) (h : ‖a ^ N‖ = 1) : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0).1 (norm_pow a N ▸ h)
  have ω1 := rt n0 (on ▸ norm_one)
  obtain ⟨n1, t, te, tn, k4⟩ := exists_teichmuller_neg_pow_mul_natCast_pow_sub_lt_one ω1 pn A C g
  obtain ⟨r₀, q1, q2⟩ := exists_between (r2.trans_lt (pow_lt_self_of_lt_one₀ r5 r4 (Nat.one_lt_pow two_ne_zero hp.out.one_lt)))
  have mu {k U} (h : IsLocalLevelParameter T ζ ϱ τ W k U) := ku k r₀ _ h.2.1 (by rw [dx, mul_one, map_pow, absoluteValue_prime_eq_inv₂ vc]; exact (pow_le_of_le_one p0.le ip.le h.1).trans_lt q1)
  obtain ⟨κ, j0, j1, j2, j3, j4, j5, j6, j7⟩ : ∃ κ < (1 : ℝ), (p : ℝ)⁻¹ ≤ κ ∧ v (ψ ^ p ^ j - algebraMap _ _ κ₀ * S ^ 𝓃) ≤ κ ∧ v ((u - 1) ^ p ^ j - s) ≤ κ ∧ v ((c⁻¹ • a₀) ^ p ^ C * S ^ g - (S ^ n - 1) ^ p ^ A) ≤ κ ∧
      ‖(-t) ^ p ^ C * n ^ p ^ A - ω ^ p ^ A * ω ^ g‖ ≤ κ ∧ r₀ / ‖ϱ 0‖ ≤ κ ∧ v (ϱ 0 • D S - p ^ j * D (1 + ϱ j • (u - 1)) / (1 + ϱ j • (u - 1))) / ‖ϱ 0‖ ≤ κ :=
    ⟨_, max_lt ip (max_lt k1 (max_lt k2 (max_lt k3 (max_lt k4 (max_lt ((div_lt_one r5).2 q2) ((div_lt_one r5).2 (isLocalLeadApproximation_unique na (ky ⊤ _ ld.1) ld (mu uk) q2.le))))))),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  rw [div_le_iff₀ r5] at j6 j7
  have uR := sub_mem ((eR u).1 uk.2.2.1) (one_mem R)
  have pw (z) (h : IsPointOverUnramifiedTower T v W z) : ‖(z u - 1) ^ p ^ j - z s‖ ≤ κ ∧ ‖z ψ ^ p ^ j - κ₀ * (ω + z s) ^ 𝓃‖ ≤ κ ∧ ‖(z a₀ / c) ^ p ^ C * (ω + z s) ^ g - ((ω + z s) ^ n - 1) ^ p ^ A‖ ≤ κ := by
    have Z := (zR z h.1).1
    have SR : S ∈ R := by simpa [hs] using add_mem sR (Z.cm ω)
    have zS : z S = ω + z s := by rw [hs, Z.sub SR (Z.cm ω), Z.cs, add_sub_cancel]
    have m1 := mul_mem (Z.cm κ₀) (pow_mem SR 𝓃)
    have m2 := mul_mem (Z.cm c⁻¹) aR
    have m3 := sub_mem (pow_mem SR n) (one_mem R)
    have m4 := mul_mem (pow_mem m2 (p ^ C)) (pow_mem SR g)
    have x1 := (Z.le (sub_mem (pow_mem uR _) sR)).trans j3
    have x2 := (Z.le (sub_mem (pow_mem ψR _) m1)).trans j2
    have x3 := (Z.le (sub_mem m4 (pow_mem m3 _))).trans (Algebra.smul_def c⁻¹ a₀ ▸ j4)
    rw [Z.sub (pow_mem uR _) sR, Z.pow uR, Z.sub ((eR u).1 uk.2.2.1) (one_mem R), Z.one] at x1
    rw [Z.sub (pow_mem ψR _) m1, Z.mu (Z.cm _) (pow_mem SR _), Z.pow ψR, Z.pow SR, Z.cs, zS] at x2
    rw [Z.sub m4 (pow_mem m3 _), Z.mu (pow_mem m2 _) (pow_mem SR _), Z.pow m2, Z.pow m3, Z.sub (pow_mem SR _) (one_mem R), Z.pow SR, Z.pow SR, Z.one, zS, Z.mu (Z.cm _) aR, Z.cs,
      PadicComplex.coe_eq, map_inv₀, ← div_eq_inv_mul] at x3
    exact ⟨x1, x2, x3⟩
  have lead (ω₂ : Qb p) (o : ω₂ ^ p ^ j = ω) (κ₂ : Qb p) (o' : κ₂ ^ p ^ j = κ₀) := norm_coeff_sub_mul_taylor_lt_one (j := j) cn (rt (NeZero.ne _) (o ▸ ω1)) (rt (NeZero.ne _) (o' ▸ κ1)) j0 j1 fun x x1 => by
    obtain ⟨z, h, i⟩ := (b1 (x + 1)).1 (by simpa)
    obtain rfl := eq_sub_of_add_eq i.symm
    exact ⟨_, _, (hc z h).1, ((zR z h.1).1.le ψR).trans ψ1, (zR z h.1).2.le, (pw z h).1, by simpa only [← o, ← o', PadicComplex.coe_eq, map_pow] using (pw z h).2.1⟩
  refine ⟨_, fd, -Real.logb p κ / (2 * p ^ C : ℕ), div_pos (neg_pos.2 (Real.logb_neg p1 (p0.trans_le j1) j0)) (by positivity), fun K₁ hK i h J k ν P li lj hJ h0 hP hν ν0 νδ => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, J = (p - 1) * N + 1 := ⟨J / (p - 1), by
    have := Y.odd
    have := hp.out.two_le
    exact (Nat.div_add_mod J (p - 1)).symm.trans (congrArg _ (Eq.trans hJ (Nat.mod_eq_of_lt (by omega))))⟩
  have c4 := fun k o => (c3 k o).1
  have kt := ky ⊤ _ ld.1
  have F0 := isFormNearOnSubgroup.of (ky H e₀ e2.1) l0 e1
  replace d2 := fun b U χ (h : IsLocalLevelParameter T ζ ϱ τ W b U) a o l => (d2 _ (up (up hF gφ) (gG (φ := χ) h a o)) b h.1).2 j l uk.1
  replace hc := fun z h => (hc z h).1
  replace nc := fun k => (nc k).1
  clear * - c4 kt F0 zp d2 hc nc lv mu uk p1 p0 ip pp ν0 νδ hν j1 j5 j6 j7 hz h0 r1 r2 r5 li lj c0 c0' c9 hK cn tn te rt ω1 lead hψ eR zR na vc dc iv hP vm Ds aR ψR b1 pw on n1 this κ1 rs ψ1 it q4
  have π1 := Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 ν0)
  have π2 : κ ≤ (((p : ℝ) ^ (-ν)) ^ 2) ^ p ^ C := by
    rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity), ← Real.logb_le_iff_le_rpow p1 (p0.trans_le j1), neg_mul, le_neg]
    exact (le_div_iff₀ (by positivity)).1 νδ
  rw [← show _ = _ from hν] at π1 π2
  have z1 : ‖ζ h - 1‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ h))).1 (lt_of_le_of_lt (by simpa [(hz h).1.pow_eq_one] using norm_sub_one_pow_sub_le_inv (norm_rootOfUnity_eq_one_sub_one_le hz h).1.le h) ip)
  filter_upwards [eventually_exists_root_inv_prime (p := p) (max_lt π1 z1) (p ^ (i + 1) * 1 + (p - 1) * N + (p - 1) * 1 + (k + 4) * p ^ A + 2), eventually_ge_atTop (j + h + i + C + 3)]
    with b ⟨σ, σ0, σ1, σb, σN, σk⟩ lb K ε ϖ β₁ ϱ₁ ω₁ β μ l ro hβ₁ hϱ₁ tω ωb hβ hμ hl
  have s1 : ‖ϱ b‖ ^ p ^ b = ‖ϱ 0‖ := by rw [← norm_pow, ← zp 0 b, zero_add]
  have s2 : ‖ϱ b‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (s1 ▸ r1)
  have s0 : σ ≤ ‖ϱ b‖ ^ p ^ 2 := le_of_pow_le_pow_left₀ (NeZero.ne (p ^ b)) (by positivity) (by rwa [σb, pow_right_comm, s1])
  have s9 : σ ^ (k + 4) ≤ ‖ϱ b‖ ^ (p + 𝓃) * σ ^ (k + 3) := (pow_succ' _ _).trans_le (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (NeZero.ne (p ^ b)) (by positivity) (by rw [σb, pow_right_comm, s1]; exact q4.le.trans (pow_le_pow_of_le_one r5.le r1 (Nat.le_mul_of_pos_left _ pp)))) (by positivity))
  obtain ⟨s3, s4, s5, s6, -, -⟩ := d5_num σ0 σ1 (norm_nonneg _) s2 s0 (norm_nonneg _) (norm_nonneg _)
    (norm_rootOfUnity_sub_one_pow_eq hz σ0 σb (show i < b by omega)) one_ne_zero (by omega) σN
  have ϱ0 := norm_pos_iff.1 (σ0.trans_le s3)
  have eb : j + (b - j) = b := by omega
  have hb := norm_div_cyclotomic_prod_sub_one_le_pow hz σ0 σ1 σb Y.odd (m := b - h) (i := i) (J := (p - 1) * N + 1) (𝓃 := 𝓃) (D := p - 2) (k := k + 3) (by omega) (by omega) (by omega) (add_three_bounds_of_mul_sq_lt hp.out.two_le lj).1 (add_three_bounds_of_mul_sq_lt hp.out.two_le lj).2.1
    s2 s3 (by simp) hβ₁ (ϱ₁ := ϱ₁) (by rwa [← zp j (b - j), eb] at hϱ₁)
  have eh : b - (b - h) = h := by omega
  have ε0 := (pow_pos σ0 (k + 3)).le
  have ε1 := pow_lt_one₀ σ0.le σ1 (k + 2).succ_ne_zero
  have ε4 : (p : ℝ)⁻¹ ≤ ((‖ϱ b‖ ^ (p + 𝓃) * σ ^ (k + 3)) ^ p ^ (b - j)) ^ p := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) s9 _) _)
    rw [← σb, ← pow_mul, ← pow_mul]
    refine pow_le_pow_of_le_one σ0.le σ1.le (le_of_le_of_eq ?_ (congrArg _ eb))
    rw [pow_add, mul_comm _ p, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith [hp.out.two_le, Nat.mul_le_mul_left ((k + 3) * p) hp.out.two_le])
  have ε5 : ‖ϱ b‖ ^ (p + 𝓃) * σ ^ (k + 3) ≤ σ ^ (k + 3) := mul_le_of_le_one_left ε0 (pow_le_one₀ (norm_nonneg _) s2)
  have ε2 := ε4.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ε5 _) _)
  have ρ0 := σ0.trans_le s3
  have ρ1 := fun n => pow_le_one₀ ρ0.le s2 (n := n)
  replace s5 := s5.trans (mul_le_of_le_one_left (by positivity) (ρ1 _))
  have sA : ‖ϱ b‖ ^ ((p - 1) * N) * ‖ϱ b‖ ^ ((p - 1) * 1) * σ ^ (k + 4) ≤ ‖ϱ b‖ ^ ((p - 1) * N) * (‖ϱ b‖ ^ (p + 𝓃) * σ ^ (k + 3)) := mul_le_mul (mul_le_of_le_one_right (by positivity) (ρ1 _)) s9 (by positivity) (by positivity)
  replace s4 := s4.trans sA
  replace s6 := (s6.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (s5.trans (pow_le_one₀ σ0.le σ1.le))))).trans sA
  replace s5 := s5.trans s9
  have y1 := (norm_rootOfUnity_eq_one_sub_one_le hz (b - i)).2
  have K1 := Nat.le_mul_of_pos_right (k + 4) (pow_pos pp A)
  have K2 : (k + 3) * p ^ A ≤ (k + 4) * p ^ A := Nat.mul_le_mul_right (p ^ A) (k + 3).le_succ
  have s7 := (sq _).trans_le ((mul_le_mul_of_nonneg_left (((le_max_left _ _).trans σN).trans (show _ ≤ ‖ζ (b - i) - 1‖ ^ (p - 2) * ‖ϱ b‖ ^ 𝓃 * σ ^ (k + 3) by
    refine (pow_le_pow_of_le_one σ0.le σ1.le (show p ^ (i + 1) + (k + 4) ≤ _ by omega)).trans ?_
    rw [pow_add σ, ← norm_rootOfUnity_sub_one_pow_eq hz σ0 σb (show i < b by omega), mul_assoc]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) y1 (by omega)) (s9.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ρ0.le s2 (by omega)) ε0)) (by positivity) (by positivity))) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have s8 := (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) y1 (n := p - 2)) (by positivity) (ρ1 𝓃))).trans (((le_max_left _ _).trans σN).trans ((pow_le_pow_of_le_one σ0.le σ1.le (show (k + 3) * p ^ A ≤ _ by omega)).trans_eq (pow_mul σ (k + 3) (p ^ A))))
  clear s9 sA y1
  replace σk := σk (k + 3)
  push_cast at σk
  generalize σ ^ (k + 3) = η at *
  obtain ⟨β', eβ⟩ : ∃ β', β' = (ζ h - 1) ^ ((p - 1) * N + 1) * ϱ 0 / (p * c) * ((ζ (b - i) - 1) ^ (p - 2) * ϱ b ^ 𝓃) := ⟨_, rfl⟩
  rw [← norm_pow (ζ _ - 1), ← norm_pow (ϱ b), ← norm_mul, ← norm_mul, ← eβ] at s7 s8
  have π3 := π2.trans (pow_le_pow_left₀ (by positivity) s7 _)
  have B1 := s8.trans (pow_le_of_le_one ε0 ε1.le (NeZero.ne _))
  have π4 := π3.trans (pow_le_of_le_one (by positivity) (mul_le_one₀ (B1.trans ε1.le) ε0 ε1.le) (NeZero.ne _))
  have π5 := j1.trans (π2.trans ((pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) π1.le) (NeZero.ne _)).trans (pow_le_of_le_one (norm_nonneg _) π1.le two_ne_zero)))
  have β0 : β' ≠ 0 := fun o => (p0.trans_le (j1.trans π4)).ne (by simp [o])
  have pq : (p : Qb p) ≠ 0 := NeZero.ne _
  replace hb : ‖β - β'‖ ≤ ‖β'‖ * η := by
    rw [← div_le_iff₀' (norm_pos_iff.2 β0), ← norm_div, sub_div, div_self β0]
    rw [eh, ← mul_div_mul_right _ _ (div_ne_zero (norm_pos_iff.1 r5) (mul_ne_zero pq c0'))] at hb
    refine le_of_eq_of_le (congrArg (fun a => ‖a - 1‖) (congrArg₂ _ ?_ ?_)) hb
    · rw [hβ]; ring
    · rw [eβ]; ring
  replace hμ : (p : ℝ) ^ (-μ) = ‖β'‖ := Eq.trans (Eq.symm hμ) (c2_eq (hb.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.2 β0) ε1)))
  have l1 : ((p : ℝ) ^ (-(μ / p ^ (b + A - C)))) ^ p ^ (b + A - C) = ‖β'‖ := by rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by positivity), hμ]
  have l2 := (pow_lt_one_iff_of_nonneg (by positivity) (NeZero.ne _)).1 (l1.trans_lt (B1.trans_lt ε1))
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one p0 l2
  choose c' f1 f2 using fun n => (ro.2.2.2 (cc n) (hK (subset_adjoin _ _ ⟨n, rfl⟩))).2
  replace f2 : ∀ n, ‖c' n ^ p ^ (b - j) - cc n‖ ≤ (p : ℝ)⁻¹ := fun n => (f2 n).trans (by rw [← one_div]; gcongr; exact cn n)
  have f3 := fun n => c5_le1 (NeZero.ne _) ((f2 n).trans ip.le) (cn n)
  have tK := ro.2.1.2.2.1
  obtain ⟨κ₂, κ2⟩ := IsAlgClosed.exists_pow_nat_eq κ₀ (pow_pos pp b)
  have κ3 := rt (NeZero.ne _) (κ2 ▸ κ1)
  have ω2 := rt (NeZero.ne _) (ωb ▸ ω1)
  obtain ⟨t', te', tt⟩ := exists_teichmuller_norm_sub_lt_one (a := -t * κ₂) (by simp [tn, κ3])
  refine ⟨Polynomial.C (-t) * PowerSeries.trunc M (.mk c'), t', fun o => by simp [o, tn, κ3] at tt, te', fun n => ?_, _, mul_pos c0 p0, fun a z ρ ⟨g1, _, g2⟩ pc rz => ?_⟩
  · rw [← Nat.cast_pow p (b - j), ← Nat.cast_mul, Polynomial.coeff_C_mul, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    split_ifs with o
    · have m := mul_mem (neg_mem (tK t te)) (f1 n)
      refine ⟨m, by simpa [tn] using f3 n, fun _ => valuation_ge_inv_ramificationIndex ro.2.1 (sub_mem m (mul_mem (tK _ te') (powerCoeff_eq_choose_mul_pow ω₁ 𝓃 n ▸ mul_mem (intCast_mem _ _) (pow_mem (tK _ tω) _)))) ?_⟩
      exact (norm_add_lt_of_lt_of_lt ((r2_mul le_rfl (b := -t) (by simp [tn])).trans_lt (norm_sub_mul_taylor_lt_one_of_prime_pow ω2 κ3 (f3 n) ((f2 n).trans_lt ip) (lead _ (by rwa [← pow_mul, ← pow_add, add_comm, eb]) _ (by rwa [← pow_mul, ← pow_add, add_comm, eb]) n))) ((r2_mul le_rfl (norm_powerCoeff_le_one ω2 𝓃 n)).trans_lt tt)).trans_eq' (congrArg _ (by ring))
    · refine ⟨by simp, by simp, fun q => (hM.not_ge (le_trans ?_ (pow_le_pow_of_le_one (by positivity) l2.le (not_lt.1 o)))).elim⟩
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg_one, neg_mul, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg q)
  obtain ⟨U, uU⟩ := c4 b (by omega)
  obtain ⟨-, a0, a1, ⟨θ, a2, a3, a4, a5⟩, a6⟩ := lv uU
  have nm : (CyclicTowerLevel₂ τ b).Normal := Subgroup.Normal.comap inferInstance _
  obtain ⟨χ, χL, χR, χ1, a6, Fχ⟩ := a6 _ (nc b)
  have x8 := d2 b U χ uU χL a6 (by omega)
  clear d2 lv nc c4 lead a6
  simp only [Function.update_self, Function.update_of_ne (show j ≠ b by omega), hψ] at x8
  rw [eR] at g1
  replace χR := it uU χR
  rw [← show ⇑θ = _ from funext a2, ← Module.End.pow_apply] at x8 χR
  obtain ⟨χ', eχ⟩ : ∃ χ', (θ ^ (p - 1)) χ = ϱ b ^ (p + 𝓃) • χ' := ⟨_, (smul_inv_smul₀ (pow_ne_zero _ ϱ0) _).symm⟩
  replace χR := rs (ϱ b ^ (p + 𝓃))⁻¹ χR
  rw [eχ, inv_smul_smul₀ (pow_ne_zero _ ϱ0)] at χR
  replace x8 := le_of_pow_le_pow_left₀ hp.out.ne_zero (by positivity) (x8.trans ε4)
  rw [eχ, ← zp j (b - j), eb, pow_right_comm, smul_pow, ← smul_sub, absoluteValue_smul_field vc, norm_pow, norm_pow, mul_pow, mul_le_mul_iff_right₀ (by positivity)] at x8
  have n1' : v χ' ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) (NeZero.ne _)).1 ((map_pow v _ _).ge.trans (by simpa only [sub_add_cancel] using c5_ad na (x8.trans (pow_le_one₀ ε0 ε1.le)) ψ1))
  have x1 := ((F0.res inf_le_left (fun _ _ => rfl) le_rfl).add na hz (((Fχ.aeval na hz dc iv vc a0 ((Polynomial.X ^ p ^ (b - h) - 1) ^ ((p - 1) * N + 1) * P)).zs hz (p ^ (b - 1))).res
    inf_le_right (fun _ _ => rfl) (by
      rw [mul_one, Int.cast_pow, Int.cast_natCast, map_pow, absoluteValue_prime_eq_inv₂ vc]
      exact (pow_le_pow_of_le_one p0.le ip.le (show 2 ≤ b - 1 by omega)).trans ((sq _).trans_le (mul_le_mul_of_nonneg_right c9 p0.le))))).fin na g2 fun y => by
        rw [hl, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
  have x2 := valuation_aeval_sub_smul_pow_le na vc s2 (ε5.trans ε1.le) a3 (m := p - 1) (r := p - 2) (by rwa [Nat.sub_add_cancel hp.out.pos]) (eh ▸ a5 (b - h) (by omega)) (a5 i (by omega)) (by rwa [norm_div]) (by rwa [norm_div])
    (π5.trans s6) χL χ1 rfl
  rw [← hP, show p - 2 + 1 = p - 1 by have := hp.out.two_le; omega, eχ, smul_smul, ← mul_assoc _ _ η, ← norm_pow (ϱ b) (p + 𝓃), ← norm_mul] at x2
  generalize Polynomial.aeval (towerActionEndomorphism T T₀) ((Polynomial.X ^ p ^ (b - h) - 1) ^ ((p - 1) * N + 1) * P) χ = X at x1 x2
  have x3 := val_sub_le_of_le na ((isLocalLeadApproximation_unique na kt (mu uU) (mu uk) le_rfl).le.trans j6) j7
  rw [sub_sub_sub_cancel_right] at x3
  replace x1 := valuation_sub_smul_le_of_three_approx na vc (a := c⁻¹ • a - c⁻¹ • a₀) (κ := (p * c * ϱ b)⁻¹) (β := β') (by rw [eβ, div_pow, div_pow, pow_succ (ϱ b) (_ * N), show p + 𝓃 = p - 2 + 2 + 𝓃 by have := hp.out.two_le; omega, pow_add (ϱ b), pow_add (ϱ b)]; field_simp) ε1.le vm n1' (by
    refine le_trans (le_of_eq_of_le ((congrArg v ?_).trans (absoluteValue_smul_field vc c⁻¹ _)) (mul_le_mul_of_nonneg_left x1 (norm_nonneg _))) (by rw [norm_inv, inv_mul_cancel_left₀ c0.ne']; exact j1.trans π4)
    have y1 := (map_ne_zero (algebraMap _ T.KK)).2 ϱ0
    have y2 : (p : T.KK) ≠ 0 := NeZero.ne _
    rw [show D (1 + ϱ b • (U - 1)) = ϱ b • D U by simp, Ds, ← mul_pow_sub_one uU.1 (p : T.KK)]
    generalize 1 + ϱ b • (U - 1) = y
    simp only [Algebra.smul_def, map_inv₀, map_mul, map_natCast, map_pow]
    field_simp
    ring) x2 (x3.trans (mul_le_mul_of_nonneg_right (π4.trans (mul_le_of_le_one_left ε0 (B1.trans ε1.le))) r5.le))
  obtain ⟨Z, z2⟩ := zR z pc.1
  clear x2 x3 Fχ a0 a1 a2 a3 a4 a5 eχ F0 mu kt hl g2 j7 s4 s5 s6 s7 σN π1 π2 π5 hβ eβ
  simp only [Algebra.smul_def] at x1
  have m1 := mul_mem (Z.cm c⁻¹) g1
  have m2 := mul_mem (Z.cm c⁻¹) aR
  have m3 := mul_mem (Z.cm β') χR
  replace x1 := (Z.le (sub_mem (sub_mem m1 m2) m3)).trans x1
  rw [Z.sub (sub_mem m1 m2) m3, Z.sub m1 m2, Z.mu (Z.cm _) g1, Z.mu (Z.cm _) aR, Z.mu (Z.cm _) χR, Z.cs, Z.cs, PadicComplex.coe_eq, map_inv₀, ← div_eq_inv_mul, ← div_eq_inv_mul, ← PadicComplex.coe_eq] at x1
  replace n1' := (Z.le χR).trans n1'
  have y1 := ((b1 _).2 ⟨z, pc, rfl⟩).le
  have ρ1 := c5_le1 (NeZero.ne _) (le_trans rz ip.le) y1
  have y2 := ultrametric_norm_add_le₃ (((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) y1 (p ^ j)).trans rz).trans j1) (pw z pc).1
  rw [sub_add_sub_cancel, ← pow_mul, ← pow_add, add_comm, eb] at y2
  have tn' : ‖((-t : Qb p) : ℂ_[p])‖ = 1 := by rwa [PadicComplex.norm_extends, norm_neg]
  obtain ⟨y3, y4⟩ := norm_mul_sub_pow_le_lead_fixed_form (q := b + A - C) ((PadicComplex.norm_extends ..).trans ω1) (by rw [PadicComplex.coe_eq, ← map_pow, on, map_one])
    (by rwa [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_natCast] at n1) z2 ρ1 tn' (by omega) (pw z pc).2.2 y2
    (by simpa only [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_mul, map_pow, map_natCast] using j5) j1 π3 s8 (norm_nonneg _) ε0 ε1.le
  have nb := PadicComplex.norm_extends p β'
  rw [PadicComplex.norm_extends] at y3 y4
  rw [neg_add, Real.rpow_add (by positivity), hμ, σk]
  refine ⟨fun o => ⟨_, by rw [← inv_one, ← tn', ← norm_inv], ?_⟩, fun o => not_le.1 fun q => (y4 (l1.symm.trans_lt (pow_lt_pow_left₀ (not_le.1 o) (by positivity) (NeZero.ne _)))).not_ge ?_⟩
  · have tl : ∀ n ≥ M, ‖(z u - 1) ^ n‖ ≤ (p : ℝ)⁻¹ := fun n l => by
      have : ‖((ρ : ℂ_[p]) ^ p ^ (b - j)) ^ n‖ ≤ (p : ℝ)⁻¹ := by
        rw [← pow_mul, norm_pow]
        refine (pow_le_pow_of_le_one (norm_nonneg _) ρ1 (le_trans l (Nat.le_mul_of_pos_left n (NeZero.pos _)))).trans (le_trans ?_ hM.le)
        exact pow_le_pow_left₀ (norm_nonneg _) ((PadicComplex.norm_extends ..).trans_le o) M
      simpa only [sub_sub_cancel] using norm_sub_le_of_norm_le_of_norm_le this ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) y1 n).trans rz)
    obtain ⟨x6, x4⟩ := c5_pol le_rfl f3 f2 ((PadicComplex.norm_extends ..).ge.trans ρ1) y1 rz M
    have ε3 := ε2.trans (pow_le_of_le_one (by positivity) (pow_le_one₀ ε0 ε1.le) hp.out.ne_zero)
    replace x8 := (Z.le (sub_mem (pow_mem χR _) ψR)).trans x8
    rw [Z.sub (pow_mem χR _) ψR, Z.pow χR] at x8
    replace x4 := le_of_pow_le_pow_left₀ (NeZero.ne _) ε0 (padicComplex_norm_sub_pow_le n1' x6 ε3 (le_of_eq_of_le (congrArg norm (by ring)) (ultrametric_norm_add_le₃ x8 ((norm_sub_le_of_norm_le_of_norm_le (norm_sub_sum_range_le_of_hasSum (hc z pc) M fun n l =>
      (norm_mul_le_right_of_norm_le_one ((PadicComplex.norm_extends ..).trans_le (cn n))).trans (tl n l)) x4).trans ε3))))
    rw [← PadicComplex.norm_extends] at hb
    have t0 := norm_pos_iff.1 (tn'.symm ▸ one_pos)
    refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_add_le₃ (ultrametric_norm_add_le₃ x1 ((norm_mul_le_right_of_norm_le_one ((norm_inv _).trans (by rw [tn', inv_one])).le).trans (y3 ((pow_le_pow_left₀ (norm_nonneg _) o _).trans_eq l1))))
      (norm_sub_le_of_norm_le_of_norm_le ((norm_mul _ _).trans_le (mul_le_mul nb.le x4 (norm_nonneg _) (norm_nonneg _))) ((norm_mul_le_right_of_norm_le_one x6).trans hb)))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, PadicComplex.coe_eq, map_add, map_mul, map_pow, map_sub] at t0 ⊢
    field_simp
    ring
  · exact le_of_eq_of_le (congrArg norm (by ring)) (norm_sub_le_of_norm_le_of_norm_le (norm_sub_le_of_norm_le_of_norm_le q ((norm_mul_le_right_of_norm_le_one n1').trans nb.le)) (x1.trans (mul_le_of_le_one_right (norm_nonneg _) ε1.le)))
end ProPGrothendieck.CurveTowers.X.L
