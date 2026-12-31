import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su)
open ProPGrothendieck.CurveTowers.T.B (conj_mem_normal_closure_powers lt_cl normal_subgroupOf_closure_powers)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} {r c c' : ℝ}
theorem mul_pow_le_mul_pow_of_odd (r0 : 0 ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : c' ≤ c) {n : ℕ} (o : Odd n) : (c' * r) ^ n ≤ c * r ^ n := by
  refine (o.pow_le_pow.2 (mul_le_mul_of_nonneg_right h r0)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one c0 c1 o.pos.ne') (pow_nonneg r0 _)
theorem one_le_abv_of_abv_sub_one_lt_one (na : IsNonarchimedean w) {ε : F} (h : w (ε - 1) < 1) : 1 ≤ w ε := by
  by_contra o
  have := absValue_add_lt_of_lt na (not_le.1 o) (w.map_sub _ _ ▸ h)
  simp at this
theorem isNearFormOfDegree_pow_mul {J : Type} {w : J → AbsoluteValue F ℝ} (na : ∀ j, IsNonarchimedean (w j)) (r0 : 0 ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : c' ≤ c) {n : ℕ} (o : Odd n) {M : Submodule ℤ F} {μ ξ ξ' a : F}
    (hμ : μ ∈ M) (b : ∀ j, w j μ ≤ r ∧ w j ξ ≤ r ∧ w j ξ' ≤ r ∧ w j (a - ξ) ≤ c * r ∧ w j (μ ^ n - ξ ^ (n - 1) * ξ') ≤ (c' * r) ^ n) : isNearFormOfDegree w r c M n (a ^ (n - 1) * ξ') := by
  refine ⟨_, Submodule.pow_mem_pow _ hμ n, fun j => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := b j
  have := (((show mlC (w j) r c 1 a ξ from ⟨by rwa [pow_one], by rwa [pow_one]⟩).pow (na j) c0 c1 (n - 1)).mul (na j) c1 (.rfl (q := 1) c0 (by rwa [pow_one]))).2
  rw [one_mul, Nat.sub_add_cancel o.pos] at this
  exact .trans (na j) this ⟨by rw [map_pow]; exact pow_le_pow_left₀ ((w j).nonneg _) b1 _, (w j).map_sub _ _ ▸ b5.trans (mul_pow_le_mul_pow_of_odd r0 c0 c1 h o)⟩
theorem exists_sum_prod_of_mem_pow (M : Submodule ℤ F) {q : ℕ} (q0 : q ≠ 0) : ∀ s ∈ M ^ q, ∃ (n : ℕ) (ξ : Fin n → Fin q → F), (∀ i k, ξ i k ∈ M) ∧ s = ∑ i, ∏ k, ξ i k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero q0
  exact exists_sum_prod_of_mem_submodule_pow M q
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {y ξ ξ' : T.KK} {w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ρ : ℝ}
theorem kummerLowerBound_log {L s} (h : IsSmoothWithCoordinate (p := p) w D L s) (y0 : y ≠ 0) {n : ℕ} (n0 : n ≠ 0) (m : y ^ n ∈ L) : w (n * D y / y) ≤ w (D s) := by
  have := kummerBound_le h m (pow_ne_zero _ y0) 1
  rw [one_mul, one_mul, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul n0 y] at this
  convert this using 2
  field_simp
theorem leadApproximation_of_abv_sub_lt (na : IsNonarchimedean w) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} (h : IsLeadApproximation T w D ζ e ξ ρ) (o : w (ξ - ξ') < ρ) : IsLeadApproximation T w D ζ e ξ' ρ :=
  ⟨h.1, h.2.mono fun m hm y hy => by simpa only [sub_add_sub_cancel] using absValue_add_lt_of_lt na (hm y hy) o⟩
theorem abv_sub_lt_of_leadApproximation (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (na : IsNonarchimedean w) {O : OpenSubgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]} (h : IsLeadApproximation T w D ζ e ξ ρ) (h' : IsLeadApproximation T w D ζ e ξ' ρ) :
    w (ξ - ξ') < ρ := by
  obtain ⟨m, o, o'⟩ := (h.2.and h'.2).exists
  obtain ⟨y, hy⟩ := exists_km_of_continuous_openSubgroup (T := T) hζ O e h.1 m
  rw [← sub_add_sub_cancel ξ (p ^ m * D y / y)]
  exact absValue_add_lt_of_lt na (by rw [w.map_sub]; exact o y hy) (o' y hy)
theorem mem_form_set_mono {J : Type} {w : J → AbsoluteValue T.KK ℝ} {K K' N U : Subgroup Y.Q} {c c' : ℝ} (r0 : 0 ≤ ρ) (k : K' ≤ K) (h : c ≤ c') (m : ξ ∈ KillingClassForms T w D ζ (fun _ => ρ) K N U c) : ξ ∈ KillingClassForms T w D ζ (fun _ => ρ) K' N U c' := by
  obtain ⟨O, e, a, b, kl, o⟩ := m
  exact ⟨O, e, a, b, ⟨k.trans kl.1, kl.2.1, fun d hd => kl.2.2 d (k hd)⟩, fun j => ⟨(o j).1, (o j).2.1, (o j).2.2.mono fun m hm y hy => (hm y hy).trans_le (mul_le_mul_of_nonneg_right h r0)⟩⟩
theorem absoluteValue_prime_eq_inv (hv : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) : w p = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Qb p) _), hv, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
end
set_option maxHeartbeats 600000 in
theorem limit_statement_of_series_growth (bs : CurveTowers.T.B.GenusOneAuxiliaryLemma) (lu : CurveTowers.T.K.SmoothLayersFormModPower) (rm : CurveTowers.T.K.SmallSizesGiveTotalInertia) (ab : M.LimitCurveAuxiliaryStatement) (db : M.EllipticAuxiliaryLemma) (fk : CurveTowers.T.K.KillingClassNormLemma) (m2 : CurveTowers.T.K.M2') (gm : CurveTowers.T.K.GM') (xa : CurveTowers.T.K.XA') (xt : CurveTowers.T.K.TowerTracesLemma) (lt : M.CharactersLift₂) : M.EllipticLeadLemma := by
  intro q x J
  obtain ⟨c1, l1, h1⟩ := m2 q x (3 / 4) (by norm_num)
  obtain ⟨c2, l2, h2⟩ := m2 q 1 (3 / 4) (by norm_num)
  obtain ⟨c, lc, c0, cc1, cc2⟩ : ∃ c < (1 : ℝ), 3 / 4 ≤ c ∧ c1 ≤ c ∧ c2 ≤ c := ⟨max (3 / 4) (max c1 c2), max_lt (by norm_num) (max_lt l1 l2), by simp, by simp, by simp⟩
  obtain ⟨c3, l3, h3⟩ := gm q (x + J) c lc
  obtain ⟨c4, l4, cc, cc3⟩ : ∃ c4 < (1 : ℝ), c ≤ c4 ∧ c3 ≤ c4 := ⟨max c c3, max_lt lc l3, by simp, by simp⟩
  have cp : 0 ≤ c := by linarith
  filter_upwards [self_mem_nhdsWithin, (((continuous_pow 8).tendsto' (1 : ℝ) 1 (by simp)).eventually_lt_const (show (1 : ℝ) < 3 by norm_num)).filter_mono nhdsWithin_le_nhds,
    (((show Continuous fun β : ℝ => c4 * (β * β) ^ q ^ (x + J) by fun_prop).tendsto' (1 : ℝ) c4 (by simp)).eventually_lt_const l4).filter_mono nhdsWithin_le_nhds] with β b1 b2 b3
  rintro p hp Y T N md r S mk V t t' e cv a1 ok eO l v ζ a α ϖ R X rfl na hv hζ - - ft sz ci n u rfl hn ⟨c5, g, g1, g2, Ψ, hΨ, hl⟩
  have b1 : 1 < β := b1
  have p3 : (3 : ℝ) ≤ p := by have := hp.1.two_le; have := Y.odd; exact_mod_cast (by omega : 3 ≤ p)
  have od : ∀ m, Odd (p ^ m) := fun m => (hp.1.odd_of_ne_two Y.odd).pow
  have bi : 0 < β⁻¹ := by positivity
  obtain ⟨α0, ϖ0⟩ := mul_ne_zero_iff.1 (norm_pos_iff.1 (bi.trans_le ci.2.1))
  have αp := norm_pos_iff.2 α0
  have nc := not_cw_lv_zero_indexedValuationSubring ft (((ab p Y T N md r S mk).2 t t' V a1 cv).2.2 _ (ker_inf_ker_le_level a 0))
  have fe := bs p Y r S l
  let O := lvO a1 a l.k
  have le : O.toSubgroup ≤ l.U.toSubgroup := ft.1 ▸ level_antitone₂ a l.k.zero_le
  have nO : l.N ≤ O.toSubgroup := (conjugatePowersSubgroup_le_lv_and_ker ft a1).1
  have nn : (l.N.subgroupOf O.toSubgroup).Normal := ⟨fun _ m u => conj_mem_normal_closure_powers _ _ (le u.2) m⟩
  have fk : CurveTowers.T.K.EveryKillingClassIsNorm p l.N O.toSubgroup := fun V' h => fk p Y l.U _ l.x _ fe V' (h.trans le)
  let w : Fin (p ^ l.k) → AbsoluteValue T.KK ℝ := fun j => v.comp (T.af ((l.x 1).1 ^ j.1)).toRingHom.injective
  have we : ∀ j z, w j z = v (T.af ((l.x 1).1 ^ j.1) z) := fun _ _ => rfl
  have wn : ∀ j, IsNonarchimedean (w j) := fun j a b => by simp only [we, map_add]; exact na _ _
  have wv : ∀ j (c : Qb p), w j (algebraMap _ _ c) = ‖c‖ := fun j c => by rw [we, tower_action_algebraMap, hv]
  choose s sm sb using fun j : Fin (p ^ l.k) => (sz j (w j) rfl).1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = β * ‖α‖ := ⟨_, rfl⟩
  have ρa : ‖α‖ ≤ ρ := by nlinarith
  have ρ0 : 0 < ρ := αp.trans_le ρa
  have pi : (p : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) p3
  have an : ∀ j, IsNonarchimedean (w j) ∧ (∀ c : Qb p, w j (algebraMap _ _ c) = ‖c‖) ∧ 0 < ρ ∧ IsSmoothWithCoordinate (w j) e.D (fx _ T.af O.toSubgroup) (s j) ∧ ∀ u ∈ O, ∃ d ∈ A.P.DistinguishedElements T (w j), d⁻¹ * u ∈ l.N :=
    fun j => ⟨wn j, wv j, ρ0, sm j, rm p Y T (w j) e.D ζ O (s j) (wn j) (wv j) hζ (sm j) l.N nO (lt_cl _ _) nn fun y hy h o => by
      by_cases y0 : y = 0
      · exact y0 ▸ zero_mem _
      refine (sz j (w j) rfl).2.2 y (lg_lv_zero_of_cu_of_mem_fx ft cv y0 hy h) (tower_mem_fixedField_iff₂.1 hy _ generator_pow_mem_conjugatePowersSubgroup) ?_
      have : w j (α⁻¹ • (p * e.D y / y)) ≤ (p : ℝ)⁻¹ * β := by
        rw [Algebra.smul_def, mul_div_assoc, map_mul, map_mul, wv, absoluteValue_prime_eq_inv (wv j), norm_inv, inv_mul_le_iff₀ αp]
        exact (mul_le_mul_of_nonneg_left (o.trans (sb j)) (by positivity)).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((w j).nonneg _) this 2) (by positivity)).trans ?_
      rw [show ((p : ℝ)⁻¹ * β) ^ 2 * p = β ^ 2 / p by field_simp, div_le_one (by positivity)]
      exact ((pow_le_pow_right₀ b1.le (by norm_num)).trans b2.le).trans p3⟩
  rw [← hρ] at sb
  obtain ⟨x0, x1⟩ := xa p Y T _ w e.D ζ (fun _ => ρ) l.N O s hζ nO nn fk an l.N le_rfl c (by linarith) _ rfl
  let MM : Submodule ℤ T.KK := (AddSubgroup.ofSub _ ⟨0, x0⟩ fun a ha b hb => sub_eq_add_neg a b ▸ (x1 a ha).2 b hb).toIntSubmodule
  have hM : ∀ ξ ∈ MM, ∀ j, w j ξ ≤ ρ := fun ξ ⟨_, _, _, _, _, o⟩ j => (o j).1
  have ld : ∀ (e' : O.toSubgroup →* Multiplicative ℤ_[p]) m y, m ≠ 0 → Continuous e' → Km T ζ e' m y → ∀ j, w j (p ^ m * e.D y / y) ≤ ρ ∧ IsLeadApproximation T (w j) e.D ζ e' (p ^ m * e.D y / y) (3 / 4 * ρ) := fun e' m y m0 ce km j =>
    ⟨by simpa only [Nat.cast_pow] using (kummerLowerBound_log (sm j) km.1 (od m).pos.ne' (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ km).1).trans (sb j), ((lu p Y T (w j) e.D ζ O (s j) (wn j) (wv j) hζ (sm j)).2.2.2 e' m ce).2 _ y km (by
      rw [map_mul, map_pow, absoluteValue_prime_eq_inv (wv j)]
      exact (mul_le_mul ((pow_le_of_le_one (by positivity) (by linarith) m0).trans pi) (sb j) ((w j).nonneg _) (by norm_num)).trans_lt (by linarith))⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap (Qb p) T.KK α := ⟨_, rfl⟩
  have Ai : ∀ z, A * α⁻¹ • z = z := fun z => by rw [hA, ← Algebra.smul_def, smul_inv_smul₀ α0]
  obtain ⟨e0, y0, k0, km0, km1⟩ := exists_character_on_conjugatePowersSubgroup (k := l.k) (f := fun m => if m ∈ l.𝓜 then p ^ l.a else 1) ft hζ a1
  have n0 : ∀ j, w j (p * e.D y0 / y0 - A) < 3 / 4 * ρ := fun j => by
    have := (sz j (w j) rfl).2.1 y0 km1
    rw [← Ai (p * e.D y0 / y0), ← mul_sub_one, map_mul, hA, wv]
    have h0 := (w j).nonneg (α⁻¹ • (p * e.D y0 / y0) - 1)
    generalize w j (α⁻¹ • (p * e.D y0 / y0) - 1) = z at this h0
    have : z < 3 / 4 := by nlinarith [sq_nonneg z]
    nlinarith
  have l0 : ∀ j, w j A ≤ ρ ∧ IsLeadApproximation T (w j) e.D ζ e0 A (3 / 4 * ρ) := fun j => ⟨by rwa [hA, wv], leadApproximation_of_abv_sub_lt (wn j) (ld e0 1 y0 one_ne_zero k0.2.1 km0 j).2 (by rw [pow_one]; exact n0 j)⟩
  have lμ : ∀ μ ∈ insert 1 (M.Lo t t' e (l.x 1) a l.k α {e.O}), ∃ e' : O.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup l.N e' ∧ ∀ j, w j (A * μ) ≤ ρ ∧ IsLeadApproximation T (w j) e.D ζ e' (A * μ) (3 / 4 * ρ) := by
    rintro _ (rfl | ⟨y, hy, hσ, rfl⟩)
    · exact ⟨e0, k0, by rwa [mul_one]⟩
    obtain ⟨e', kl, km⟩ := exists_padic_character_of_le_towerAuxiliarySubgroup hζ lt (lv_eq_lk ft l.k) fe l.cl.2.1 (map_eq_one_and_le_one_or_ofAdd_one_and_eq_pow (f := fun _ => 1) fun _ => le_rfl) hy.1 hy.2.1 (conjugatePowersSubgroup_le_towerAuxiliarySubgroup ft cv hy hσ fun m => .inr (eO ▸ (nc m).1))
    refine ⟨e', ⟨nO, kl.2.1, fun d hd => kl.2.2 d (powersSubgroup_le_of_dvd _ _ (Fin.cases dvd_rfl (Fin.cases dvd_rfl fun _ => one_dvd _)) hd)⟩, ?_⟩
    simpa only [Ai, pow_one] using ld e' 1 y one_ne_zero kl.2.1 km
  have q4 : 3 / 4 * ρ ≤ c * ρ := mul_le_mul_of_nonneg_right c0 ρ0.le
  obtain ⟨s0, ms, hs⟩ := isNearFormOfDegree_pow_mul₂ wn ρ0.le cp lc.le Y.odd (fun j => by rw [absoluteValue_prime_eq_inv (wv j)]; linarith) l.cs.2.2.2.1 (A := A) hM (fun μ hμ => by
    obtain ⟨e', kl, o⟩ := lμ μ hμ
    refine ⟨mem_form_set_mono ρ0.le le_rfl c0 ⟨O, e', nO, le_rfl, kl, o⟩, ?_⟩
    rintro _ ⟨y, hy, hσ, rfl⟩
    obtain ⟨e1, k1, km⟩ := exists_padic_character_of_le_towerAuxiliarySubgroup hζ lt (lv_eq_lk ft l.k) fe l.cl.2.1 (map_eq_one_and_le_one_or_ofAdd_one_and_eq_pow (f := fun m => if m ∈ l.𝓜 then 0 else 1) fun m => by split_ifs <;> simp) hy.1 hy.2.1
      (conjugatePowersSubgroup_le_towerAuxiliarySubgroup ft cv hy hσ fun m => (em (m ∈ l.𝓜)).imp (fun h => by simp [h]) (nc m).2)
    obtain ⟨y', km'⟩ := exists_km_of_continuous_openSubgroup (T := T) hζ O e1 k1.2.1 l.a
    obtain ⟨ν, hν, b⟩ := h1 p Y T _ w e.D ζ (fun _ => ρ) l.N O s hζ nO nn fk an rfl e' _ _ y' (tower_mem_fixedField_iff₂.2 (layer_le_towerAuxiliarySubgroup ft hζ k1 km')) (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ km').1 rfl kl fun j => ⟨sb j, (o j).2⟩
    have hν : ν ∈ MM := mem_form_set_mono ρ0.le le_rfl cc1 hν
    have o' := ld e1 _ y' l.cs.2.2.2.1 k1.2.1 km'
    refine isNearFormOfDegree_pow_mul wn ρ0.le cp lc.le cc1 (od _) hν fun j => ⟨hM _ hν j, (o' j).1, (o j).1, ?_, b j⟩
    have := (abv_sub_lt_of_leadApproximation hζ (wn j) (O := O) (ld e1 1 y one_ne_zero k1.2.1 km j).2 (o' j).2).le.trans q4
    rw [pow_one] at this
    rwa [Ai]) (by
    rintro _ ⟨y, hy, hσ, rfl⟩
    rw [Ai]
    refine ⟨fun j => (kummerLowerBound_log (sm j) hy.1 hp.1.ne_zero hy.2.1).trans (sb j), fun i => ?_⟩
    have f1 : l.N ≤ towerAuxiliarySubgroup y := conjugatePowersSubgroup_le_towerAuxiliarySubgroup ft cv hy hσ fun m => (em (m ∈ l.𝓜)).imp (fun h => by simpa only [if_pos h] using dvd_pow_self p l.cs.2.2.2.1) (nc m).2
    have f2 : (y0 * y ^ i) ^ p ^ 1 ∈ fx (Qb p) T.af O.toSubgroup := by
      rw [mul_pow, pow_right_comm]
      exact mul_mem (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ km0).1 (pow_mem (by rw [pow_one]; exact hy.2.1) _)
    obtain ⟨ν, hν, b⟩ := h2 p Y T _ w e.D ζ (fun _ => ρ) l.N O s hζ nO nn fk an rfl e0 _ _ _
      (mul_mem (tower_mem_fixedField_iff₂.2 fun d hd => (pow_mem_fixed_and_mem_towerAuxiliarySubgroup hζ km0).2 ⟨d, nO hd⟩ (by rw [k0.2.2 ⟨d, nO hd⟩ hd]; simp)) (pow_mem (tower_mem_fixedField_iff₂.2 f1) i)) f2 rfl k0 fun j => ⟨sb j, (l0 j).2⟩
    have hν : ν ∈ MM := mem_form_set_mono ρ0.le le_rfl cc2 hν
    simp only [pow_one] at b f2
    have z0 := km0.1
    have z1 := hy.1
    refine isNearFormOfDegree_pow_mul wn ρ0.le cp lc.le cc2 (hp.1.odd_of_ne_two Y.odd) hν fun j => ⟨hM _ hν j, (kummerLowerBound_log (sm j) (mul_ne_zero z0 (pow_ne_zero _ z1)) hp.1.ne_zero f2).trans (sb j), (l0 j).1, ?_, b j⟩
    rw [(w j).map_sub]
    refine Eq.trans_le (congrArg (w j) ?_) ((n0 j).le.trans q4)
    rw [Derivation.leibniz, ← zpow_natCast, Derivation.leibniz_zpow, zpow_sub_one₀ z1]
    simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_natCast]
    field_simp
    ring) _ Ψ hΨ
  rw [← pow_add] at ms hs hl
  obtain ⟨n', ξ, hξ, rfl⟩ := exists_sum_prod_of_mem_pow MM (od _).pos.ne' s0 ms
  obtain ⟨μ, hμ, b⟩ := (h3 p Y T _ w e.D ζ (fun _ => ρ) l.N O s hζ nO nn fk an rfl).2 n' ξ hξ
  have o0 := ok.2.2 (lvO a1 a 0) (ker_inf_ker_le_level a 0)
  obtain ⟨y1, y2⟩ := w2_S ok (U := lvO a1 a 0) (ker_inf_ker_le_level a 0)
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have dx : e.D (e.x (TowerLevelSubgroup t t' a 0)) = 2 * e.y (TowerLevelSubgroup t t' a 0) := y2.dx
  have d0 : 2 * e.y (TowerLevelSubgroup t t' a 0) ≠ 0 := mul_ne_zero two_ne_zero y1
  obtain ⟨d1, d2, -⟩ := db p T.KK v e.D (fx _ T.af (TowerLevelSubgroup t t' a 0)) Y.odd na hv _ _ _ X ϖ _ o0.2.1 o0.1
    ⟨fun z => ((tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic.1 z).tower_top (IntermediateField.extendScalars (tower_fixedField_top_le T (TowerLevelSubgroup t t' a 0)))⟩ (dx ▸ d0) ci.1
  have d2 : v (ϖ • e.D X - 1) < 1 := by
    have : v (ϖ • e.D X * (2 * e.y (TowerLevelSubgroup t t' a 0)) / e.D (e.x (TowerLevelSubgroup t t' a 0)) - 1) < 1 := d2
    rwa [dx, mul_div_cancel_right₀ _ d0] at this
  have sX := d1 (dx ▸ mul_mem (ofNat_mem _ 2) (coordinates_mem_fixed ok (U := lvO a1 a 0) (ker_inf_ker_le_level a 0)).2)
  rw [← ft.1] at sX
  have kn : l.K ≤ l.N := powersSubgroup_le_of_dvd _ _ (Fin.cases dvd_rfl (Fin.cases (dvd_zero _) fun _ => dvd_rfl))
  obtain ⟨H, e', a2, a3, kl, o⟩ := xt p Y T v e.D ζ l.U X na hv hζ sX l.K l.N O _ w ρ c4 _ (l.x 1).2 (normal_subgroupOf_closure_powers _ _) (normal_subgroupOf_closure_powers _ _) kn le generator_pow_mem_conjugatePowersSubgroup
    (fun i => (pow_mem_lv_iff_pow_dvd (characters_apply_generator_one ft).1 (characters_apply_generator_one ft).2 i).1) (od _).pos.ne' we μ (mem_form_set_mono ρ0.le kn cc3 hμ)
  have c5p := bi.trans_le g1
  have e1 := one_le_abv_of_abv_sub_one_lt_one na d2
  have g3 : 1 ≤ β * ‖c5‖ := by rwa [← inv_le_iff_one_le_mul₀' (by linarith)]
  have g4 := ci.2.2.1
  rw [norm_mul] at g4
  have cp4 : 0 < c4 := by linarith
  refine ⟨H, e', c5, algebraMap _ _ (ϖ / c5) * (∑ i : Fin _, T.af ((l.x 1).1 ^ i.1) μ) / ϖ • e.D X, g, u + J, l.a + J, ⟨le_sup_left.trans a2, a2 (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)), a3⟩, kl, g2,
    (inv_anti₀ (by positivity) (b2.le.trans p3)).trans (inv_pow β 8 ▸ pow_le_pow_left₀ bi.le g1 8), ⟨kl.2.1, (o ()).2.2.mono fun m hm y hy => ?_⟩,
    absValue_pow_mul_pow_sub_pow_lt_one na hp.1 Y.odd _ (c := c4) (A := A) (g := fun i => T.af ((l.x 1).1 ^ i.1) Ψ) ρ0.le (fun j => hμ.elim fun _ ⟨_, _, _, _, o⟩ => (o j).1) (fun j => ?_) (by rw [absoluteValue_prime_eq_inv hv]; linarith) (by rw [absoluteValue_prime_eq_inv hv]; linarith) ?_
      (by simpa using ci.1.2.1 0) ?_ d2, by rw [← hn]; ring⟩
  · have z0 : ϖ • e.D X ≠ 0 := v.pos_iff.1 (one_pos.trans_le e1)
    have z1 := right_ne_zero_of_smul z0
    have z2 : algebraMap (Qb p) T.KK ϖ ≠ 0 := (map_ne_zero _).2 ϖ0
    have z3 : algebraMap (Qb p) T.KK c5 ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 c5p)
    have z4 := hy.1
    rw [show _ - _ = (p ^ m * e.D y / y - ∑ i : Fin _, T.af ((l.x 1).1 ^ i.1) μ) * algebraMap _ _ ϖ / ϖ • e.D X by
      simp only [Derivation.smul_apply, Algebra.smul_def, map_div₀, Algebra.algebraMap_self, RingHom.id_apply]; field_simp, map_div₀, map_mul, hv]
    refine (div_le_self (by positivity) e1).trans_lt ((mul_lt_mul_of_pos_right (hm y hy) (norm_pos_iff.2 ϖ0)).trans_le ?_)
    have : c4 * (β * β) ≤ 1 := (mul_le_mul_of_nonneg_left (le_self_pow₀ (by nlinarith) (od _).pos.ne') cp4.le).trans b3.le
    have : c4 * β * (‖α‖ * ‖ϖ‖) ≤ c4 * β * (β * ‖c5‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hρ]
    nlinarith
  · have := absValue_add_le_of_le (wn j) ((b j).trans (mul_pow_le_mul_pow_of_odd ρ0.le cp4.le l4.le cc3 (od _))) ((w j).map_sub _ _ ▸ (hs j).2.trans (mul_le_mul_of_nonneg_right cc (by positivity)))
    rwa [sub_add_sub_cancel, we, map_sub, map_pow _ μ, map_mul _ _ Ψ, map_pow _ A, hA, tower_action_algebraMap, ← hA] at this
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) cp4.le).trans_lt b3
    rw [hv, norm_div, hρ, div_mul_eq_mul_div, div_le_iff₀ c5p]
    nlinarith
  · rwa [Finset.sum_range, Algebra.smul_def, map_pow (algebraMap (Qb p) T.KK), mul_div_assoc, map_mul (algebraMap (Qb p) T.KK), ← hA] at hl
end ProPGrothendieck.CurveTowers.U
