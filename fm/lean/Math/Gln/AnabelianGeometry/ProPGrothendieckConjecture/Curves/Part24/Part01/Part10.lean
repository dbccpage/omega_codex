import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part35
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
section
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)
structure mgH (O : Subgroup Y.Q) (P : ValuationSubring T.KK → Prop) (t : T.KK) : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  vi : ∀ d, ∀ a ∈ fx (Qb p) T.af O, v (T.af d a) = v a
  pl : ∀ {V}, P V → IsPlaceTrivialOnConstants (Qb p) V
  res : ∀ {V a}, P V → a ∈ V → ∃ c : Qb p, mxE V a c
  tM : ∀ d, T.af d t = t
  t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1
  t2 : ∀ {V}, P V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c
  cj : ∀ {V V'} {c : Qb p}, P V → P V' → mxE V t c → mxE V' t c → ∃ d, ∀ z, T.af d z ∈ V ↔ z ∈ V'
  mv : ∀ {V}, P V → ∀ d, ∃ V', P V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V'
  ur : ∀ {V} {c : Qb p}, P V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)
  dv : ∀ {V y} {c : Qb p}, P V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n
  fn : ∀ {y}, y ≠ 0 → {c : Qb p | ∃ V, P V ∧ mxE V t c ∧ V.valuation y ≠ 1}.Finite
  sp : ∀ {V d}, P V → d ∉ O → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ ¬ V.valuation (T.af d b - b) < 1
  bd : ∀ {V a} {c : Qb p}, P V → a ∈ regularAtPlacesSubring P → (∀ d, v (T.af d a) ≤ v a) → mxE V a c → ‖c‖ ≤ v a
  ne : ∃ V, P V
end
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t a b y : T.KK} {V V' : ValuationSubring T.KK} {c : Qb p}
variable (H : mgH T v O P t)
include H
theorem valuation_eq_zpow_of_conjugate_place {d} (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') {n : ℤ} (e : V.valuation (T.af d y) = V.valuation (t - algebraMap _ _ c) ^ n) : V'.valuation y = V'.valuation (t - algebraMap _ _ c) ^ n := by
  rw [← map_zpow₀, ← (valuation_comap_isEquiv_of_comap_eq (T.af d : T.KK →+* T.KK) (SetLike.ext h)).eq_iff, Valuation.comap_apply, Valuation.comap_apply, RingHom.coe_coe, e, map_zpow₀, map_sub (T.af d), H.tM, T.lin.1, map_zpow₀]
theorem af_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (d : Y.Q) : T.af d a ∈ regularAtPlacesSubring P := fun _ h => (H.mv h d).elim fun _ k => (k.2 a).2 (m _ k.1)
theorem algebraMap_mem_regularAtPlacesSubring₂ (c : Qb p) : algebraMap _ T.KK c ∈ regularAtPlacesSubring P := fun _ h => place_algebraMap_mem (H.pl h) c
theorem sub_algebraMap_mem_regularAtPlacesSubring (c : Qb p) : t - algebraMap _ T.KK c ∈ regularAtPlacesSubring P := sub_mem (fun _ h => (H.t2 h).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ (H.pl h) e.2) (algebraMap_mem_regularAtPlacesSubring₂ H c)
theorem valuation_sub_const_eq_one_of_not_mxE (h : P V) (n : ¬ mxE V t c) : V.valuation (t - algebraMap _ _ c) = 1 := ((V.valuation_le_one_iff _).2 (sub_algebraMap_mem_regularAtPlacesSubring H c V h)).eq_of_not_lt n
theorem div_sub_algebraMap_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (h : ∀ V, P V → mxE V t c → V.valuation a < 1) : a / (t - algebraMap _ _ c) ∈ regularAtPlacesSubring P := fun V k => by
  rw [← V.valuation_le_one_iff, map_div₀]
  refine div_le_one_of_le₀ ?_ zero_le
  by_cases e : mxE V t c
  · exact H.ur k e _ (h V k e)
  · rw [valuation_sub_const_eq_one_of_not_mxE H k e, V.valuation_le_one_iff]; exact m V k
theorem valuation_prod_sub_const_zpow (h : P V) (e : mxE V t c) (S : Finset (Qb p)) (n : Qb p → ℤ) : V.valuation (∏ c ∈ S, (t - algebraMap _ _ c) ^ n c) = if c ∈ S then V.valuation (t - algebraMap _ _ c) ^ n c else 1 := by
  simp only [map_prod, map_zpow₀]
  exact Finset.prod_eq_ite c fun d _ o => by rw [valuation_sub_const_eq_one_of_not_mxE H h fun e' => o (place_residue_unique (H.pl h) e' e), one_zpow]
theorem abs_sub_value_eq_one (h : P V) (e : mxE V t c) : v (t - algebraMap _ _ c) = 1 := (H.t2 h).elim fun d k => place_residue_unique (H.pl h) k.2 e ▸ H.t1 d k.1
theorem norm_value_conjugate_le {d} (h : P V) (m : b ∈ regularAtPlacesSubring P) (o : b ∈ fx (Qb p) T.af O) (e : mxE V (T.af d b) c) : ‖c‖ ≤ v b := (H.bd h (af_mem_regularAtPlacesSubring H m d) (fun g => by rw [← padicTower_action_mul, H.vi _ b o, H.vi _ b o]) e).trans_eq (H.vi d b o)
theorem exists_bound_norm_values_regular (m : a ∈ regularAtPlacesSubring P) : ∃ B, ∀ V (c : Qb p), P V → mxE V a c → ‖c‖ ≤ B := by
  obtain ⟨d, -, k⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (IsLocallyConstant.continuous (f := fun d => v (T.af d a)) ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨_, (T.lin.2 a).preimage (continuous_const_mul g⁻¹), by simp, fun x o => by rw [← mul_inv_cancel_left g x, padicTower_action_mul, show T.af (g⁻¹ * x) a = a from o]⟩)).continuousOn
  exact ⟨_, fun V c h e => (H.mv h d⁻¹).elim fun U u => H.bd u.1 (af_mem_regularAtPlacesSubring H m d) (fun g => padicTower_action_mul g d a ▸ k trivial) (residue_value_of_action u.2 (by rwa [← padicTower_action_mul, inv_mul_cancel, map_one]))⟩
variable [Fintype (Y.Q ⧸ O)]
theorem exists_regular_injective_conjugate_values (h : P V) : ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 ∧ ∃ β : Y.Q ⧸ O → Qb p, (∀ q, mxE V (T.af q.out b) (β q)) ∧ Function.Injective β := by
  let M : Submodule (Qb p) T.KK := ⟨⟨⟨{b | b ∈ regularAtPlacesSubring P ∧ b ∈ fx (Qb p) T.af O}, fun a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩⟩, zero_mem _, zero_mem _⟩,
    fun c w a => ⟨Algebra.smul_def c w ▸ mul_mem (algebraMap_mem_regularAtPlacesSubring₂ H c) a.1, IntermediateField.smul_mem _ a.2⟩⟩
  let N : _ → _ → Submodule (Qb p) T.KK := fun q q' : Y.Q ⧸ O => ⟨⟨⟨{b | V.valuation (T.af q'.out b - T.af q.out b) < 1}, fun {a b} m n => by
      simpa [add_sub_add_comm] using V.valuation.map_add_lt m n⟩, by simp⟩, fun c a m => by
    change V.valuation _ < 1
    rw [section12_lemma23, section12_lemma23, ← smul_sub, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (place_algebraMap_mem (H.pl h) c))).trans_lt m⟩
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i : {i : (Y.Q ⧸ O) × (Y.Q ⧸ O) // i.1 ≠ i.2} => (N i.1.1 i.1.2).comap M.subtype) fun ⟨⟨q, q'⟩, n⟩ e => by
    obtain ⟨U, u, k⟩ := H.mv h q.out
    obtain ⟨b, m, m', o⟩ := H.sp (d := q.out⁻¹ * q'.out) u fun o => n (by rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 o)
    rw [← valuation_action_lt_one_iff k, map_sub, ← padicTower_action_mul, mul_inv_cancel_left] at o
    exact o (e.ge (show (⟨b, m, m'⟩ : M) ∈ _ from trivial))
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) (show 0 < (v b + 1)⁻¹ by have := v.nonneg b; positivity)
  choose β e using fun q : Y.Q ⧸ O => H.res h (af_mem_regularAtPlacesSubring H (c • b).2.1 q.out V h)
  refine ⟨_, (c • b).2.1, (c • b).2.2, ?_, β, e, fun q q' o => by_contra fun n => hb ⟨(q, q'), n⟩ ((Submodule.smul_mem_iff _ (norm_pos_iff.1 c0)).1 ?_)⟩
  · have := v.nonneg b
    rw [Submodule.coe_smul, abv_smul_eq_norm_mul H.vc]
    exact (mul_le_mul c1.le (le_add_of_nonneg_right zero_le_one) this (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl (by positivity))
  · have := valueAtPlace_sub (e q') (e q)
    rwa [mxE, o, sub_self, map_zero, sub_zero] at this
theorem exists_regular_separated_conjugate_values : ∃ C : ℝ, 1 ≤ C ∧ ∀ V, P V → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 ∧ ∃ β : Y.Q ⧸ O → Qb p, (∀ q, mxE V (T.af q.out b) (β q)) ∧ ∀ q q', q ≠ q' → 1 ≤ C * ‖β q - β q'‖ := by
  let J : Ideal (regularAtPlacesSubring P) :=
    { carrier := {r | ∃ C : ℝ, 1 ≤ C ∧ ∀ V, P V → ∀ γ : Qb p, mxE V r.1 γ → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 ∧ ∃ β : Y.Q ⧸ O → Qb p, (∀ q, mxE V (T.af q.out b) (β q)) ∧ ∀ q q', q ≠ q' → ‖γ‖ ≤ C * ‖β q - β q'‖}
      zero_mem' := ⟨1, le_rfl, fun V h γ e => ⟨0, zero_mem _, zero_mem _, by simp, 0, by simp [mxE], by simp [place_residue_unique (H.pl h) e (d := 0) (by simp)]⟩⟩
      add_mem' := fun {r s} ⟨C, c, i⟩ ⟨C', _, i'⟩ => ⟨max C C', le_max_of_le_left c, fun V h γ e => by
        obtain ⟨α, a⟩ := H.res h (r.2 V h)
        obtain ⟨α', a'⟩ := H.res h (s.2 V h)
        obtain rfl := place_residue_unique (H.pl h) e (place_valuation_add_sub_lt_one a a')
        rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max α α') with l | l
        · obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := i V h _ a
          exact ⟨b, b1, b2, b3, β, b4, fun q q' n => l.trans ((b5 q q' n).trans (by gcongr; exact le_max_left _ _))⟩
        · obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := i' V h _ a'
          exact ⟨b, b1, b2, b3, β, b4, fun q q' n => l.trans ((b5 q q' n).trans (by gcongr; exact le_max_right _ _))⟩⟩
      smul_mem' := fun r s ⟨C, c, i⟩ => ⟨max 1 (exists_bound_norm_values_regular H r.2).choose * C, one_le_mul_of_one_le_of_one_le (le_max_left _ _) c, fun V h γ e => by
        obtain ⟨α, a⟩ := H.res h (r.2 V h)
        obtain ⟨α', a'⟩ := H.res h (s.2 V h)
        obtain rfl := place_residue_unique (H.pl h) e (place_valuation_mul_sub_lt_one (H.pl h) a a')
        obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := i V h _ a'
        exact ⟨b, b1, b2, b3, β, b4, fun q q' n => by
          rw [norm_mul, mul_assoc]; exact mul_le_mul (le_max_of_le_right ((exists_bound_norm_values_regular H r.2).choose_spec _ _ h a)) (b5 q q' n) (norm_nonneg _) (by positivity)⟩⟩ }
  suffices (1 : regularAtPlacesSubring P) ∈ J from this.imp fun C k => ⟨k.1, fun V h => by simpa using k.2 V h 1 (by simp [mxE])⟩
  have K : ∀ V, P V → ∃ Δ ∈ J, (∀ d, T.af d Δ.1 = Δ) ∧ ∃ γ : Qb p, γ ≠ 0 ∧ mxE V Δ.1 γ := fun V h => by
    obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := exists_regular_injective_conjugate_values H h
    have ev : ∀ {V}, P V → ∀ {β : Y.Q ⧸ O → Qb p}, (∀ q, mxE V (T.af q.out b) (β q)) → mxE V (∏ i : (Y.Q ⧸ O) × (Y.Q ⧸ O), if i.1 = i.2 then 1 else T.af i.1.out b - T.af i.2.out b)
        (∏ i : (Y.Q ⧸ O) × (Y.Q ⧸ O), if i.1 = i.2 then 1 else β i.1 - β i.2) := fun h _ e => valueAtPlace_prod (H.pl h) _ fun i => by
      split_ifs
      exacts [by simp [mxE], valueAtPlace_sub (e _) (e _)]
    refine ⟨⟨_, fun U u => (Classical.axiomOfChoice fun q : Y.Q ⧸ O => H.res u (af_mem_regularAtPlacesSubring H b1 q.out U u)).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ (H.pl u) (ev u e)⟩, ⟨1, le_rfl, fun U u γ e => ?_⟩, fun d => ?_, _,
      Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs with o; exacts [one_ne_zero, sub_ne_zero.2 (b5.ne o)], ev h b4⟩
    · choose α a using fun q : Y.Q ⧸ O => H.res u (af_mem_regularAtPlacesSubring H b1 q.out U u)
      have l : ∀ q, ‖α q‖ ≤ 1 := fun q => (norm_value_conjugate_le H u b1 b2 (a q)).trans b3
      refine ⟨b, b1, b2, b3, α, a, fun q q' n => ?_⟩
      rw [place_residue_unique (H.pl u) e (ev u a), ← Finset.prod_erase_mul _ _ (Finset.mem_univ (q, q')), norm_mul, if_neg n, norm_prod]
      gcongr
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      split_ifs
      exacts [norm_one.le, by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (l _) (by rw [norm_neg]; exact l _))]
    · rw [map_prod]
      refine Fintype.prod_equiv ((MulAction.toPerm d).prodCongr (MulAction.toPerm d)) _ _ fun i => ?_
      simp [apply_ite (T.af d), action_smul_quotient_out b2]
  by_contra n
  obtain ⟨m, mx, le⟩ := J.exists_le_maximal ((Ideal.ne_top_iff_one J).2 n)
  have := mx.isPrime
  obtain ⟨V, h⟩ := H.ne
  obtain ⟨Δ, j, i, γ, γ0, e⟩ := K V h
  have Δ0 : Δ.1 ≠ 0 := fun o => by simpa [o] using valuation_eq_one_of_value_ne_zero₇ (H.pl h) e γ0
  choose! U u1 u2 u3 using fun c (k : c ∈ (H.fn Δ0).toFinset) => (H.fn Δ0).mem_toFinset.1 k
  choose! w hw using fun c k => H.dv (u1 c k) (u2 c k) Δ0
  have r : (∏ c ∈ (H.fn Δ0).toFinset, (t - algebraMap _ _ c) ^ ((w c).toNat : ℤ)) / Δ ∈ regularAtPlacesSubring P := fun V h => by
    obtain ⟨c, -, e⟩ := H.t2 h
    rw [← V.valuation_le_one_iff, map_div₀, valuation_prod_sub_const_zpow H h e]
    refine div_le_one_of_le₀ ?_ zero_le
    split_ifs with k
    · obtain ⟨d, o⟩ := H.cj (u1 c k) h (u2 c k) e
      rw [valuation_eq_zpow_of_conjugate_place H o ((congrArg _ (i d)).trans (hw c k))]
      exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (v.ne_zero_iff.1 (abs_sub_value_eq_one H h e ▸ one_ne_zero)))) e.le (Int.self_le_toNat _)
    · exact (by_contra fun o => k ((H.fn Δ0).mem_toFinset.2 ⟨V, h, e, o⟩) : _ = _).ge
  have : ∏ c ∈ (H.fn Δ0).toFinset, (⟨_, sub_algebraMap_mem_regularAtPlacesSubring H c⟩ : regularAtPlacesSubring P) ^ (w c).toNat ∈ m := by
    convert m.mul_mem_left ⟨_, r⟩ (le j) using 1
    ext; simp [div_mul_cancel₀ _ Δ0, -Int.ofNat_toNat]
  obtain ⟨c, k, o⟩ := Ideal.IsPrime.prod_mem_iff.1 this
  obtain ⟨Δ, j, i, γ, γ0, e⟩ := K _ (u1 c k)
  have := m.mul_mem_left ⟨_, algebraMap_mem_regularAtPlacesSubring₂ H γ⁻¹⟩ (sub_mem (le j) (m.mul_mem_left ⟨_, div_sub_algebraMap_mem_regularAtPlacesSubring H (c := c) (sub_mem Δ.2 (algebraMap_mem_regularAtPlacesSubring₂ H γ)) fun V h e' => (H.cj (u1 c k) h (u2 c k) e').elim fun d o =>
    residue_value_of_action o ((i d).symm ▸ e)⟩ (mx.isPrime.mem_of_pow_mem _ o)))
  refine mx.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  convert this using 1
  ext; simp [div_mul_cancel₀ _ (v.ne_zero_iff.1 (abs_sub_value_eq_one H (u1 c k) (u2 c k) ▸ one_ne_zero)), γ0]
theorem exists_fibre_separating_functions : ∃ C : ℝ, 1 ≤ C ∧ ∀ y ≠ 0, (∀ d ∈ O, ∃ c : Qb p, c ≠ 0 ∧ T.af d y = c • y) → ∀ c : Qb p, ∃ (e : Y.Q ⧸ O → T.KK) (n : Y.Q ⧸ O → ℤ), ∑ q, e q = 1 ∧ (∀ q, e q ∈ regularAtPlacesSubring P ∧ e q ∈ fx (Qb p) T.af O ∧ v (e q) ≤ C) ∧
    ∀ V, P V → mxE V t c → ∃ q, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n q ∧ ∀ q' ≠ q, V.valuation (e q') < 1 := by
  obtain ⟨C, c1, h⟩ := exists_regular_separated_conjugate_values H
  refine ⟨C ^ Fintype.card (Y.Q ⧸ O), one_le_pow₀ c1, fun y y0 hy c => ?_⟩
  obtain ⟨U, u, u'⟩ : ∃ U, P U ∧ ∀ V, P V → mxE V t c → mxE U t c := by
    by_cases o : ∃ U, P U ∧ mxE U t c
    exacts [o.imp fun _ k => ⟨k.1, fun _ _ _ => k.2⟩, H.ne.imp fun _ k => ⟨k, fun V a b => (o ⟨V, a, b⟩).elim⟩]
  obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := h U u
  have ij : Function.Injective β := fun q q' o => by_contra fun n => by simpa [o, not_le.2 zero_lt_one] using b5 q q' n
  choose! n hn using fun (q : Y.Q ⧸ O) (e : mxE U t c) => H.dv u e ((map_ne_zero (T.af q.out)).2 y0)
  refine ⟨fun q => aeval b (Lagrange.basis Finset.univ β q), n, by rw [← map_sum, Lagrange.sum_basis ij.injOn Finset.univ_nonempty, map_one], fun q => ⟨fun V k => place_aeval_mem (H.pl k) (b1 V k) _,
    aeval_mem_adjoin_singleton _ _ |> (Algebra.adjoin_le (S := (fx (Qb p) T.af O).toSubalgebra) (Set.singleton_subset_iff.2 b2)), ?_⟩, fun V k e => ?_⟩
  · simp only [Lagrange.basis, map_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun q' m => show _ ≤ C from ?_).trans (by rw [Finset.prod_const]; exact pow_le_pow_right₀ c1 (Finset.card_le_univ _))
    have o := (Finset.ne_of_mem_erase m).symm
    rw [Lagrange.basisDivisor, map_mul, map_mul, aeval_C, H.vc, map_sub, aeval_X, aeval_C, norm_inv]
    refine (mul_le_of_le_one_right (by positivity) (abv_sub_le_of_le_of_le H.na b3 (H.vc _ ▸ (norm_value_conjugate_le H u b1 b2 (b4 q')).trans b3))).trans ?_
    exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (sub_ne_zero.2 (ij.ne o)))).2 (b5 _ _ o)
  · obtain ⟨d, o⟩ := H.cj u k (u' V k e) e
    refine ⟨d, valuation_eq_zpow_of_conjugate_place H o ?_, fun q' m => ?_⟩
    · obtain ⟨r, f⟩ := QuotientGroup.mk_out_eq_mul O d
      obtain ⟨a, a0, g⟩ := hy r r.2
      rw [← hn _ (u' V k e), f, padicTower_action_mul, g, section12_lemma23, Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_ne_zero (H.pl u) a0, one_mul]
    · have := mxE_aeval (H.pl k) (residue_value_of_action o (action_quotient_out b2 d ▸ b4 d)) (Lagrange.basis Finset.univ β q')
      rwa [Lagrange.eval_basis_of_ne m (Finset.mem_univ _), mxE, map_zero, sub_zero] at this
end ProPGrothendieck.CurveTowers.T.L
