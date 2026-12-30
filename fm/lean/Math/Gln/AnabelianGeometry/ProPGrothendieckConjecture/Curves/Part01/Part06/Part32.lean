import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part31
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t a b y : T.KK} {V V' : ValuationSubring T.KK} {c : Qb p}
theorem tower_act_mul_apply₂ (d e : Y.Q) (a : T.KK) : T.af (d * e) a = T.af d (T.af e a) := by rw [map_mul]; rfl
theorem act_quotient_out_eq_of_mem_fixedField (m : b ∈ fx (Qb p) T.af O) (d : Y.Q) : T.af (d : Y.Q ⧸ O).out b = T.af d b := by
  obtain ⟨o, e⟩ := QuotientGroup.mk_out_eq_mul O d
  rw [e, tower_act_mul_apply₂, (tower_mem_fixedField_iff T _ _).1 m _ o.2]
theorem act_smul_out_eq_of_mem_fixedField (m : b ∈ fx (Qb p) T.af O) (d : Y.Q) (q : Y.Q ⧸ O) : T.af (d • q).out b = T.af d (T.af q.out b) := by
  rw [← MulAction.Quotient.mk_smul_out, act_quotient_out_eq_of_mem_fixedField m, smul_eq_mul, tower_act_mul_apply₂]
theorem valuation_act_lt_one_iff₅ {d} (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') (a : T.KK) : V.valuation (T.af d a) < 1 ↔ V'.valuation a < 1 := valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) h a
theorem valueAtPlace_of_act {d} (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') (e : mxE V (T.af d a) c) : mxE V' a c := (valuation_act_lt_one_iff₅ h _).1 (by rwa [map_sub, T.lin.1])
variable (H : mxH T v O P t)
include H
theorem valuation_eq_zpow_of_valuation_act_eq {d} (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') {n : ℤ} (e : V.valuation (T.af d y) = V.valuation (t - algebraMap _ _ c) ^ n) : V'.valuation y = V'.valuation (t - algebraMap _ _ c) ^ n := by
  rw [← map_zpow₀, ← (valuation_comap_isEquiv_of_comap_eq (T.af d : T.KK →+* T.KK) (SetLike.ext h)).eq_iff, Valuation.comap_apply, Valuation.comap_apply, RingHom.coe_coe, e, map_zpow₀, map_sub (T.af d), H.tM, T.lin.1, map_zpow₀]
theorem act_mem_regularAtPlacesSubring_of_mem (m : a ∈ regularAtPlacesSubring P) (d : Y.Q) : T.af d a ∈ regularAtPlacesSubring P := fun _ h => (H.mv h d).elim fun _ k => (k.2 a).2 (m _ k.1)
theorem const_mem_regularAtPlacesSubring (c : Qb p) : algebraMap _ T.KK c ∈ regularAtPlacesSubring P := fun _ h => place_algebraMap_mem (H.pl h) c
theorem sub_algebraMap_mem_regularAtPlacesSubring₂ (c : Qb p) : t - algebraMap _ T.KK c ∈ regularAtPlacesSubring P := sub_mem (fun _ h => (H.t2 h).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ (H.pl h) e.2) (const_mem_regularAtPlacesSubring H c)
theorem valuation_sub_algebraMap_eq_one_of_not_valueAtPlace (h : P V) (n : ¬ mxE V t c) : V.valuation (t - algebraMap _ _ c) = 1 := ((V.valuation_le_one_iff _).2 (sub_algebraMap_mem_regularAtPlacesSubring₂ H c V h)).eq_of_not_lt n
theorem div_sub_algebraMap_mem_regularAtPlacesSubring₂ (m : a ∈ regularAtPlacesSubring P) (h : ∀ V, P V → mxE V t c → V.valuation a < 1) : a / (t - algebraMap _ _ c) ∈ regularAtPlacesSubring P := fun V k => by
  rw [← V.valuation_le_one_iff, map_div₀]
  refine div_le_one_of_le₀ ?_ zero_le
  by_cases e : mxE V t c
  · exact H.ur k e _ (h V k e)
  · rw [valuation_sub_algebraMap_eq_one_of_not_valueAtPlace H k e, V.valuation_le_one_iff]; exact m V k
theorem valuation_prod_sub_algebraMap_zpow (h : P V) (e : mxE V t c) (S : Finset (Qb p)) (n : Qb p → ℤ) : V.valuation (∏ c ∈ S, (t - algebraMap _ _ c) ^ n c) = if c ∈ S then V.valuation (t - algebraMap _ _ c) ^ n c else 1 := by
  simp only [map_prod, map_zpow₀]
  exact Finset.prod_eq_ite c fun d _ o => by rw [valuation_sub_algebraMap_eq_one_of_not_valueAtPlace H h fun e' => o (place_residue_unique (H.pl h) e' e), one_zpow]
theorem val_sub_algebraMap_eq_one_of_valueAtPlace (h : P V) (e : mxE V t c) : v (t - algebraMap _ _ c) = 1 := (H.t2 h).elim fun d k => place_residue_unique (H.pl h) k.2 e ▸ H.t1 d k.1
variable [Fintype (Y.Q ⧸ O)]
theorem exists_regular_injective_values_on_cosets (h : P V) : ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 ∧ ∃ β : Y.Q ⧸ O → Qb p, (∀ q, mxE V (T.af q.out b) (β q)) ∧ Function.Injective β := by
  let M : Submodule (Qb p) T.KK := ⟨⟨⟨{b | b ∈ regularAtPlacesSubring P ∧ b ∈ fx (Qb p) T.af O}, fun a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩⟩, zero_mem _, zero_mem _⟩,
    fun c w a => ⟨Algebra.smul_def c w ▸ mul_mem (const_mem_regularAtPlacesSubring H c) a.1, IntermediateField.smul_mem _ a.2⟩⟩
  let N : _ → _ → Submodule (Qb p) T.KK := fun q q' : Y.Q ⧸ O => ⟨⟨⟨{b | V.valuation (T.af q'.out b - T.af q.out b) < 1}, fun {a b} m n => by
      simpa [add_sub_add_comm] using V.valuation.map_add_lt m n⟩, by simp⟩, fun c a m => by
    change V.valuation _ < 1
    rw [fieldAction_smul, fieldAction_smul, ← smul_sub, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (place_algebraMap_mem (H.pl h) c))).trans_lt m⟩
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i : {i : (Y.Q ⧸ O) × (Y.Q ⧸ O) // i.1 ≠ i.2} => (N i.1.1 i.1.2).comap M.subtype) fun ⟨⟨q, q'⟩, n⟩ e => by
    obtain ⟨U, u, k⟩ := H.mv h q.out
    obtain ⟨b, m, m', o⟩ := H.sp (d := q.out⁻¹ * q'.out) u fun o => n (by rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 o)
    rw [← valuation_act_lt_one_iff₅ k, map_sub, ← tower_act_mul_apply₂, mul_inv_cancel_left] at o
    exact o (e.ge (show (⟨b, m, m'⟩ : M) ∈ _ from trivial))
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) (show 0 < (v b + 1)⁻¹ by have := v.nonneg b; positivity)
  choose β e using fun q : Y.Q ⧸ O => H.res h (act_mem_regularAtPlacesSubring_of_mem H (c • b).2.1 q.out V h)
  refine ⟨_, (c • b).2.1, (c • b).2.2, ?_, β, e, fun q q' o => by_contra fun n => hb ⟨(q, q'), n⟩ ((Submodule.smul_mem_iff _ (norm_pos_iff.1 c0)).1 ?_)⟩
  · have := v.nonneg b
    rw [Submodule.coe_smul, abv_smul_eq_norm_mul H.vc]
    exact (mul_le_mul c1.le (le_add_of_nonneg_right zero_le_one) this (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl (by positivity))
  · have := valueAtPlace_sub (e q') (e q)
    rwa [mxE, o, sub_self, map_zero, sub_zero] at this
theorem exists_regular_separated_values_on_cosets : ∃ C : ℝ, 1 ≤ C ∧ ∀ V, P V → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 ∧ ∃ β : Y.Q ⧸ O → Qb p, (∀ q, mxE V (T.af q.out b) (β q)) ∧ ∀ q q', q ≠ q' → 1 ≤ C * ‖β q - β q'‖ := by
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
      smul_mem' := fun r s ⟨C, c, i⟩ => ⟨max 1 (v r) * C, one_le_mul_of_one_le_of_one_le (le_max_left _ _) c, fun V h γ e => by
        obtain ⟨α, a⟩ := H.res h (r.2 V h)
        obtain ⟨α', a'⟩ := H.res h (s.2 V h)
        obtain rfl := place_residue_unique (H.pl h) e (place_valuation_mul_sub_lt_one (H.pl h) a a')
        obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := i V h _ a'
        exact ⟨b, b1, b2, b3, β, b4, fun q q' n => by
          rw [norm_mul, mul_assoc]; exact mul_le_mul (le_max_of_le_right (H.bd h r.2 a)) (b5 q q' n) (norm_nonneg _) (by positivity)⟩⟩ }
  suffices (1 : regularAtPlacesSubring P) ∈ J from this.imp fun C k => ⟨k.1, fun V h => by simpa using k.2 V h 1 (by simp [mxE])⟩
  have K : ∀ V, P V → ∃ Δ ∈ J, (∀ d, T.af d Δ.1 = Δ) ∧ ∃ γ : Qb p, γ ≠ 0 ∧ mxE V Δ.1 γ := fun V h => by
    obtain ⟨b, b1, b2, b3, β, b4, b5⟩ := exists_regular_injective_values_on_cosets H h
    have ev : ∀ {V}, P V → ∀ {β : Y.Q ⧸ O → Qb p}, (∀ q, mxE V (T.af q.out b) (β q)) → mxE V (∏ i : (Y.Q ⧸ O) × (Y.Q ⧸ O), if i.1 = i.2 then 1 else T.af i.1.out b - T.af i.2.out b)
        (∏ i : (Y.Q ⧸ O) × (Y.Q ⧸ O), if i.1 = i.2 then 1 else β i.1 - β i.2) := fun h _ e => valueAtPlace_prod (H.pl h) _ fun i => by
      split_ifs
      exacts [by simp [mxE], valueAtPlace_sub (e _) (e _)]
    refine ⟨⟨_, fun U u => (Classical.axiomOfChoice fun q : Y.Q ⧸ O => H.res u (act_mem_regularAtPlacesSubring_of_mem H b1 q.out U u)).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ (H.pl u) (ev u e)⟩, ⟨1, le_rfl, fun U u γ e => ?_⟩, fun d => ?_, _,
      Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs with o; exacts [one_ne_zero, sub_ne_zero.2 (b5.ne o)], ev h b4⟩
    · choose α a using fun q : Y.Q ⧸ O => H.res u (act_mem_regularAtPlacesSubring_of_mem H b1 q.out U u)
      have l : ∀ q, ‖α q‖ ≤ 1 := fun q => (H.bd u (act_mem_regularAtPlacesSubring_of_mem H b1 _) (a q)).trans (H.vi _ b ▸ b3)
      refine ⟨b, b1, b2, b3, α, a, fun q q' n => ?_⟩
      rw [place_residue_unique (H.pl u) e (ev u a), ← Finset.prod_erase_mul _ _ (Finset.mem_univ (q, q')), norm_mul, if_neg n, norm_prod]
      gcongr
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      split_ifs
      exacts [norm_one.le, by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (l _) (by rw [norm_neg]; exact l _))]
    · rw [map_prod]
      refine Fintype.prod_equiv ((MulAction.toPerm d).prodCongr (MulAction.toPerm d)) _ _ fun i => ?_
      simp [apply_ite (T.af d), act_smul_out_eq_of_mem_fixedField b2]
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
    rw [← V.valuation_le_one_iff, map_div₀, valuation_prod_sub_algebraMap_zpow H h e]
    refine div_le_one_of_le₀ ?_ zero_le
    split_ifs with k
    · obtain ⟨d, o⟩ := H.cj (u1 c k) h (u2 c k) e
      rw [valuation_eq_zpow_of_valuation_act_eq H o ((congrArg _ (i d)).trans (hw c k))]
      exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (v.ne_zero_iff.1 (val_sub_algebraMap_eq_one_of_valueAtPlace H h e ▸ one_ne_zero)))) e.le (Int.self_le_toNat _)
    · exact (by_contra fun o => k ((H.fn Δ0).mem_toFinset.2 ⟨V, h, e, o⟩) : _ = _).ge
  have : ∏ c ∈ (H.fn Δ0).toFinset, (⟨_, sub_algebraMap_mem_regularAtPlacesSubring₂ H c⟩ : regularAtPlacesSubring P) ^ (w c).toNat ∈ m := by
    convert m.mul_mem_left ⟨_, r⟩ (le j) using 1
    ext; simp [div_mul_cancel₀ _ Δ0, -Int.ofNat_toNat]
  obtain ⟨c, k, o⟩ := Ideal.IsPrime.prod_mem_iff.1 this
  obtain ⟨Δ, j, i, γ, γ0, e⟩ := K _ (u1 c k)
  have := m.mul_mem_left ⟨_, const_mem_regularAtPlacesSubring H γ⁻¹⟩ (sub_mem (le j) (m.mul_mem_left ⟨_, div_sub_algebraMap_mem_regularAtPlacesSubring₂ H (c := c) (sub_mem Δ.2 (const_mem_regularAtPlacesSubring H γ)) fun V h e' => (H.cj (u1 c k) h (u2 c k) e').elim fun d o =>
    valueAtPlace_of_act o ((i d).symm ▸ e)⟩ (mx.isPrime.mem_of_pow_mem _ o)))
  refine mx.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  convert this using 1
  ext; simp [div_mul_cancel₀ _ (v.ne_zero_iff.1 (val_sub_algebraMap_eq_one_of_valueAtPlace H (u1 c k) (u2 c k) ▸ one_ne_zero)), γ0]
theorem exists_fibre_separating_functions₂ : ∃ C : ℝ, 1 ≤ C ∧ ∀ y ≠ 0, (∀ d ∈ O, ∃ c : Qb p, c ≠ 0 ∧ T.af d y = c • y) → ∀ c : Qb p, ∃ (e : Y.Q ⧸ O → T.KK) (n : Y.Q ⧸ O → ℤ), ∑ q, e q = 1 ∧ (∀ q, e q ∈ regularAtPlacesSubring P ∧ e q ∈ fx (Qb p) T.af O ∧ v (e q) ≤ C) ∧
    ∀ V, P V → mxE V t c → ∃ q, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n q ∧ ∀ q' ≠ q, V.valuation (e q') < 1 := by
  obtain ⟨C, c1, h⟩ := exists_regular_separated_values_on_cosets H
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
    refine (mul_le_of_le_one_right (by positivity) (abv_sub_le_of_le_of_le H.na b3 (H.vc _ ▸ (H.bd u (act_mem_regularAtPlacesSubring_of_mem H b1 _) (b4 q')).trans (H.vi _ b ▸ b3)))).trans ?_
    exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (sub_ne_zero.2 (ij.ne o)))).2 (b5 _ _ o)
  · obtain ⟨d, o⟩ := H.cj u k (u' V k e) e
    refine ⟨d, valuation_eq_zpow_of_valuation_act_eq H o ?_, fun q' m => ?_⟩
    · obtain ⟨r, f⟩ := QuotientGroup.mk_out_eq_mul O d
      obtain ⟨a, a0, g⟩ := hy r r.2
      rw [← hn _ (u' V k e), f, tower_act_mul_apply₂, g, fieldAction_smul, Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_ne_zero (H.pl u) a0, one_mul]
    · have := mxE_aeval (H.pl k) (valueAtPlace_of_act o (act_quotient_out_eq_of_mem_fixedField b2 d ▸ b4 d)) (Lagrange.basis Finset.univ β q')
      rwa [Lagrange.eval_basis_of_ne m (Finset.mem_univ _), mxE, map_zero, sub_zero] at this
theorem exists_val_deriv_le_mul_on_fixedField {D : Derivation (Qb p) T.KK T.KK} (h : ∀ a ∈ fx (Qb p) T.af ⊤, v (D a) ≤ v a) : ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ C * v a := by
  obtain ⟨V, k⟩ := H.ne
  obtain ⟨b, -, b2, -, β, b4, b5⟩ := exists_regular_injective_values_on_cosets H k
  have ij : Set.InjOn (fun q : Y.Q ⧸ O => T.af q.out b) (Finset.univ : Finset (Y.Q ⧸ O)) := fun q _ q' _ o => b5 (place_residue_unique (H.pl k) (b4 q) (by rw [show T.af q.out b = _ from o]; exact b4 q'))
  refine ⟨max 1 (∑ i ∈ Finset.range (Fintype.card (Y.Q ⧸ O)), (∑ q, v ((Lagrange.basis Finset.univ (fun q : Y.Q ⧸ O => T.af q.out b) q).coeff i)) * (v (D (b ^ i)) + v (b ^ i))), le_max_left _ _, fun a m => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg a))
  set f := Lagrange.interpolate Finset.univ (fun q : Y.Q ⧸ O => T.af q.out b) fun q => T.af q.out a with hf
  have dg : f.degree < Fintype.card (Y.Q ⧸ O) := Lagrange.degree_interpolate_lt _ ij
  have ev : ∀ q : Y.Q ⧸ O, f.eval (T.af q.out b) = T.af q.out a := fun q => Lagrange.eval_interpolate_at_node _ ij (Finset.mem_univ q)
  have fM : ∀ i, f.coeff i ∈ fx (Qb p) T.af ⊤ := fun i => (tower_mem_fixedField_top_iff T _).2 fun d => by
    have : f.map (T.af d : T.KK →+* T.KK) = f := Lagrange.eq_interpolate_of_eval_eq _ ij (degree_map_le.trans_lt dg) fun q _ => by
      rw [← smul_inv_smul d q, act_smul_out_eq_of_mem_fixedField b2, act_smul_out_eq_of_mem_fixedField m, ← ev]
      exact eval_map_apply (T.af d : T.KK →+* T.KK) _
    simpa using congrArg (coeff · i) this
  have e := ev (1 : Y.Q)
  rw [act_quotient_out_eq_of_mem_fixedField b2, act_quotient_out_eq_of_mem_fixedField m, map_one, RingAut.one_apply, RingAut.one_apply, eval_eq_sum_range' (n := Fintype.card (Y.Q ⧸ O)) (by
    obtain o | o := eq_or_ne f 0
    exacts [by simp [o, Fintype.card_pos], (natDegree_lt_iff_degree_lt o).2 dg])] at e
  conv_lhs => rw [← e, map_sum]
  rw [Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have l : v (f.coeff i) ≤ (∑ q, v ((Lagrange.basis Finset.univ (fun q : Y.Q ⧸ O => T.af q.out b) q).coeff i)) * v a := by
    rw [hf, Lagrange.interpolate_apply, finsetSum_coeff, Finset.sum_mul]
    exact (v.sum_le _ _).trans (Finset.sum_le_sum fun q _ => by rw [coeff_C_mul, map_mul, H.vi, mul_comm])
  rw [D.leibniz, mul_right_comm, mul_add]
  refine (v.add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_eq_mul, map_mul]; exact mul_le_mul_of_nonneg_right l (v.nonneg _)
  · rw [smul_eq_mul, map_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((h _ (fM i)).trans l) (v.nonneg _)
end ProPGrothendieck.CurveTowers.A.P
