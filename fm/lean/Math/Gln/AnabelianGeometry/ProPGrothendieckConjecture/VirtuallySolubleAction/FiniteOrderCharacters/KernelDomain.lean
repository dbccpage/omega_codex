import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.IndexDividesRank.AdaptedBasis
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
theorem mk_dom {A I : Type} [Fintype I] (U : Filter A) [U.NeBot] (x : A → I → ℝ) (hx : ∀ a i, x a i < 1) (h1 : ∀ i, Tendsto (x · i) U (𝓝 1))
    (tr : ∀ i j, i ≠ j → (∀ N, ∀ᶠ a in U, x a i ≤ x a j ^ N) ∨ ∀ N, ∀ᶠ a in U, x a j ≤ x a i ^ N) (w : (I →₀ ℕ) → ℝ) {M M' : ℝ} (m0 : 0 ≤ M') (m : M' < M) (ex : ∃ d, w d = M) (hw : ∀ e, w e = M ∨ w e ≤ M') :
    ∃ d a, 0 < w d * ∏ i, x a i ^ d i ∧ ∀ e ≠ d, w e * ∏ i, x a i ^ e i < w d * ∏ i, x a i ^ d i := by
  have ps : ∀ᶠ a in U, ∀ i, 0 < x a i := eventually_all.2 fun i => (h1 i).eventually (lt_mem_nhds one_pos)
  let r (i j : I) : Prop := ∀ N, ∀ᶠ a in U, x a i ≤ x a j ^ N
  have : IsStrictTotalOrder I r := {
    trichotomous := fun i j a b => by_contra fun n => (tr i j n).elim a b
    irrefl := fun i h => by
      obtain ⟨a, u, v⟩ := ((h 2).and ps).exists
      nlinarith [hx a i, v i]
    trans := fun i j k a b N => ((a 1).and (b N)).mono fun _ h => (h.1.trans_eq (pow_one _)).trans h.2 }
  obtain ⟨d, hd, mn⟩ := (Finsupp.Lex.wellFounded_of_finite r (wellFounded_lt (α := ℕ))).has_min {d | w d = M} ex
  have hd : w d = M := hd
  have lm : Tendsto (fun a => M * ∏ i, x a i ^ d i) U (𝓝 M) := by simpa using (tendsto_finsetProd Finset.univ fun i _ => (h1 i).pow (d i)).const_mul M
  obtain ⟨a, ⟨u, v⟩, q⟩ := (((lm.eventually (lt_mem_nhds m)).and ps).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h : r i j => h (∑ i, d i + 1))).exists
  have P (e : I →₀ ℕ) : 0 < ∏ i, x a i ^ e i := Finset.prod_pos fun i _ => pow_pos (v i) _
  refine ⟨d, a, hd ▸ m0.trans_lt u, fun e n => hd ▸ (hw e).elim (fun h => h ▸ mul_lt_mul_of_pos_left ?_ (h ▸ m0.trans_lt m)) fun h =>
    ((mul_le_mul_of_nonneg_right h (P e).le).trans (mul_le_of_le_one_right m0 (Finset.prod_le_one₀ (fun i _ => (pow_pos (v i) _).le) fun i _ => pow_le_one₀ (v i).le (hx a i).le))).trans_lt u⟩
  obtain ⟨i, s, t⟩ : Pi.Lex r (· < ·) d e := by_contra fun z => n (DFunLike.coe_injective ((Pi.trichotomous_lex r (β := fun _ => ℕ) (· < ·) (wf := Finite.wellFounded_of_trans_of_irrefl r)).trichotomous e d (mn e h) z))
  have L j : Real.log (x a j) < 0 := Real.log_neg (v j) (hx a j)
  rw [← Real.log_lt_log_iff (P e) (P d), Real.log_prod fun i _ => (pow_pos (v i) _).ne', Real.log_prod fun i _ => (pow_pos (v i) _).ne', ← sub_neg, ← Finset.sum_sub_distrib]
  set N := ∑ i, d i + 1 with hN
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine neg_of_mul_neg_right (((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum (g := fun j => (if j = i then N * Real.log (x a i) else 0) - d j * Real.log (x a i)) fun j _ => ?_)).trans_lt ?_) N0
  · have d0 : (0 : ℝ) ≤ d j := (d j).cast_nonneg
    have := mul_nonpos_of_nonneg_of_nonpos d0 (L i).le
    simp only [Real.log_pow]
    split_ifs with z
    · subst z
      have : (d j : ℝ) + 1 ≤ e j := by exact_mod_cast t
      nlinarith [mul_nonneg N0 (mul_nonneg (sub_nonneg.2 this) (neg_pos.2 (L j)).le)]
    · rcases tr j i z with h | h
      · rw [← s j h]; linarith
      · have := Real.log_le_log (v i) (q i j h)
        rw [Real.log_pow] at this
        nlinarith [mul_nonneg N0 (mul_nonneg (e j).cast_nonneg (neg_pos.2 (L j)).le), mul_le_mul_of_nonneg_left this d0]
  · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hN]
    push_cast
    linarith [L i]
variable {p : ℕ} [hp : Fact p.Prime]
theorem mk_sum {D : Type} {t : D → ℂ_[p]} (h : HasSum t 0) {d} (d0 : 0 < ‖t d‖) (l : ∀ e ≠ d, ‖t e‖ < ‖t d‖) : False := by
  obtain ⟨F, u, v⟩ := ((Tendsto.eventually h (Metric.ball_mem_nhds 0 d0)).and (eventually_ge_atTop {d})).exists
  have := sub_mem (H := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] d0) u (sum_mem (t := F.erase d) fun e m => mem_ball_zero_iff.2 (l e (Finset.ne_of_mem_erase m)))
  rw [← Finset.add_sum_erase F t (Finset.singleton_subset_iff.1 v), add_sub_cancel_right] at this
  exact (mem_ball_zero_iff.1 this).false
theorem norm_pow_prime_pow_sub_one_le_max {z : ℂ_[p]} (h : ‖z - 1‖ ≤ 1) (k : ℕ) : ‖z ^ p ^ k - 1‖ ≤ max (‖z - 1‖ ^ p ^ k) (‖(p : ℂ_[p])‖ * ‖z - 1‖) := by
  have := add_pow_prime_pow_eq hp.out (z - 1) 1 k
  rw [sub_add_cancel, one_pow, mul_one, add_right_comm] at this
  rw [this, add_sub_cancel_right]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [one_pow, mul_one, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem padicComplex_norm_pow_sub_one_le₂ {z : ℂ_[p]} (h : ‖z - 1‖ ≤ 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = (z ^ n - 1) * (z - 1) + (z ^ n - 1) + (z - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)) le_rfl)
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h).trans ih
theorem mk_lt {z : ℂ_[p]} {n : ℕ} (h : z ^ p ^ n = 1) : ‖z - 1‖ < 1 := HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (show ‖z ^ p ^ n - 1‖ < 1 by simp [h])
theorem mk_lo (n : ℕ) {z : ℂ_[p]} (h : z ^ p ^ n = 1) (o : z ≠ 1) : ‖(p : ℂ_[p])‖ ≤ ‖z - 1‖ := by
  induction n generalizing z with
  | zero => simp [o] at h
  | succ n ih =>
    have l := (mk_lt h).le
    by_cases e : z ^ p = 1
    · have := (mul_eq_zero.1 ((geom_sum_mul z p).trans (sub_eq_zero.2 e))).resolve_right (sub_ne_zero.2 o)
      simpa [this] using IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) (norm_nonneg _) fun i _ => padicComplex_norm_pow_sub_one_le₂ l i
    · exact (ih (by rw [← pow_mul, ← pow_succ', h]) e).trans (padicComplex_norm_pow_sub_one_le₂ l p)
theorem ultrafilter_elimination_of_generators {A I V : Type} [Fintype I] [AddCommGroup V] [Module ℤ_[p] V] (U : Ultrafilter A) (K : A → Submodule ℤ_[p] V) (o : A → V → ℕ) (ho : ∀ a y z, o a y ≤ o a z → ∃ c : ℤ_[p], y - c • z ∈ K a)
    (t₀ : I → V) (k : ℕ) (hk : k ≤ Fintype.card I) : ∃ (s : Finset I) (t : I → V), s.card = k ∧ (∀ i, t₀ i ∈ Submodule.span ℤ_[p] (Set.range t)) ∧ ∀ j ∈ s, ∀ i ≠ j,
      (∀ n, ∀ᶠ a in U, t i ∈ K a ⊔ Submodule.span ℤ_[p] {(p : ℤ_[p]) ^ n • t j}) ∨ i ∈ s ∧ ∀ n, ∀ᶠ a in U, t j ∈ K a ⊔ Submodule.span ℤ_[p] {(p : ℤ_[p]) ^ n • t i} := by
  induction k with
  | zero => exact ⟨∅, t₀, rfl, fun i => Submodule.subset_span ⟨i, rfl⟩, by simp⟩
  | succ k ih =>
    obtain ⟨s, t, rfl, sp, h⟩ := ih (Nat.le_of_succ_le hk)
    have ne : sᶜ.Nonempty := Finset.card_pos.1 (by rw [Finset.card_compl]; omega)
    obtain ⟨l, hl⟩ := Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall (f := (U : Filter A)) fun a => sᶜ.exists_max_image (fun i => o a (t i)) ne)
    have ls : l ∉ s := Finset.mem_compl.1 hl.exists.choose_spec.1
    have (i : I) : ∃ c : ℤ_[p], (i ∈ insert l s → c = 0) ∧ (i ∉ insert l s → ∀ n, ∀ᶠ a in U, t i - c • t l ∈ K a ⊔ Submodule.span ℤ_[p] {(p : ℤ_[p]) ^ n • t l}) := by
      by_cases m : i ∈ insert l s
      · exact ⟨0, fun _ => rfl, fun z => absurd m z⟩
      choose! g hg using fun a => ho a (t i) (t l)
      obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds (U.map g) (by simp)
      refine ⟨c, fun z => absurd z m, fun _ n => ?_⟩
      filter_upwards [hl, Tendsto.eventually (f := g) hc (Metric.closedBall_mem_nhds c (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-n : ℤ)))] with a u v
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_iff_norm.1 v))
      refine Submodule.mem_sup.2 ⟨_, hg a (u.2 i (Finset.mem_compl.2 fun z => m (Finset.mem_insert_of_mem z))), _, Submodule.mem_span_singleton.2 ⟨b, rfl⟩, ?_⟩
      rw [smul_smul, hb, sub_smul]; abel
    choose c c0 c1 using this
    have e i (m : i ∈ insert l s) : t i - c i • t l = t i := by rw [c0 i m, zero_smul, sub_zero]
    have el := e l (Finset.mem_insert_self l s)
    have hl j (m : j ∈ s) := (h j m l fun z => ls (z ▸ m)).resolve_right fun z => ls z.1
    refine ⟨insert l s, fun i => t i - c i • t l, Finset.card_insert_of_notMem ls, fun i => Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_) (sp i), fun j m i n => ?_⟩
    · rw [← sub_add_cancel (t i) (c i • t l)]
      exact add_mem (Submodule.subset_span ⟨i, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, el⟩))
    · simp only [e j m]
      by_cases mi : i ∈ insert l s
      · simp only [e i mi]
        rcases Finset.mem_insert.1 m with rfl | m
        · exact Or.inr ⟨mi, hl i ((Finset.mem_insert.1 mi).resolve_left n)⟩
        · exact (h j m i n).imp_right fun z => ⟨mi, z.2⟩
      · rcases Finset.mem_insert.1 m with rfl | m
        · exact Or.inl (c1 i mi)
        · exact Or.inl fun k => (((h j m i n).resolve_right (fun z => mi (Finset.mem_insert_of_mem z.1)) k).and (hl j m k)).mono fun a z => sub_mem z.1 (Submodule.smul_mem _ _ z.2)
theorem mk_fin {J D : Type} [Fintype J] (c : J → ℂ_[p]) (u : D → J → ℤ_[p]) {d} (h : ∑ j, c j * zC p (u d j) ≠ 0) :
    ∃ M M' : ℝ, 0 ≤ M' ∧ M' < M ∧ (∃ d, ‖∑ j, c j * zC p (u d j)‖ = M) ∧ ∀ e, ‖∑ j, c j * zC p (u e j)‖ = M ∨ ‖∑ j, c j * zC p (u e j)‖ ≤ M' := by
  let g (v : J → ℤ_[p]) := ∑ j, c j * zC p (v j)
  have cg : Continuous g := continuous_finsetSum _ fun j _ => continuous_const.mul (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_apply j))
  have n := norm_pos_iff.2 h
  obtain ⟨ε, e0, e1⟩ := exists_between n
  have k (a b : ℂ_[p]) (h : ‖a - b‖ ≤ ε) : max ε ‖a‖ ≤ max ε ‖b‖ := max_le (le_max_left _ _) (by
    simpa using (IsUltrametricDist.norm_add_le_max (a - b) b).trans (max_le_max h le_rfl))
  have f := (IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq fun v => max ε ‖g v‖).2 fun v => ((cg.tendsto v).eventually (Metric.closedBall_mem_nhds _ e0)).mono fun w h =>
    le_antisymm (k _ _ (mem_closedBall_iff_norm.1 h)) (k _ _ (mem_closedBall_iff_norm'.1 h)))).subset (Set.range_comp_subset_range u _)
  obtain ⟨_, ⟨b, rfl⟩, mx⟩ := Set.exists_max_image _ id f ⟨_, d, rfl⟩
  have l : ε < ‖g (u b)‖ := by simpa using e1.trans_le ((le_max_right _ _).trans (mx _ ⟨d, rfl⟩))
  obtain ⟨M', ⟨-, a⟩, my⟩ := Set.exists_max_image _ id ((f.insert ε).inter_of_left (Set.Iio ‖g (u b)‖)) ⟨ε, Set.mem_insert _ _, l⟩
  refine ⟨_, M', e0.le.trans (my ε ⟨Set.mem_insert _ _, l⟩), a, ⟨b, rfl⟩, fun e => ((le_max_right _ _).trans ((mx _ ⟨e, rfl⟩).trans_eq (max_eq_right l.le))).eq_or_lt.imp_right fun z => ?_⟩
  exact (le_max_right _ _).trans (my _ ⟨Set.mem_insert_of_mem _ ⟨e, rfl⟩, max_lt l z⟩)
theorem mk_hs {I J : Type} [Fintype J] (f : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p]) (L : MvPowerSeries I ℤ_[p] →+ ℂ_[p]) (k : Continuous L) :
    HasSum (fun d => (∑ j, c j * zC p (coeff d (f j))) * L (monomial d 1)) (∑ j, c j * L (f j)) := by
  have (a : ℤ_[p]) g : L (C a * g) = zC p a * L g := PadicInt.denseRange_intCast.induction_on (p := fun a => L (C a * g) = zC p a * L g) a
    (isClosed_eq (k.comp (WithPiTopology.continuous_C.mul continuous_const)) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).mul continuous_const)) fun n => by
      simp only [map_intCast, ← zsmul_eq_mul, map_zsmul]
  refine (funext fun d => ?_ : _ = fun d => (∑ j, c j * zC p (coeff d (f j))) * L (monomial d 1)) ▸ hasSum_sum fun j _ => ((WithPiTopology.hasSum_of_monomials_self (f j)).map L k).mul_left (c j)
  simp only [Finset.sum_mul, Function.comp, mul_assoc, ← this, ← smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]
variable {I : Type} [Fintype I]
theorem exists_change_of_variables_eval_eq (t : I → I → ℤ_[p]) (h : ∀ i, Pi.single i 1 ∈ Submodule.span ℤ_[p] (Set.range t)) : (∀ i, t i ≠ 0) ∧ ∃ φ φ' : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p], Continuous φ ∧ (∀ f, φ (φ' f) = f) ∧
    ∀ (ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]) (ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]), Continuous ψ → Continuous ev → (∀ i, 1 + ev (X i) = ψ (ofAdd (Pi.single i 1))) → ∀ i, ev (φ (X i)) = ψ (ofAdd (t i)) - 1 := by
  let g := Fintype.linearCombination ℤ_[p] t
  have gi i : g (Pi.single i 1) = t i := by simp [g]
  have s : Function.Surjective g := LinearMap.range_eq_top.1 (by
    rw [Fintype.range_linearCombination, eq_top_iff, ← (Pi.basisFun ℤ_[p] I).span_eq]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using h i))
  choose u hu using s
  obtain ⟨χ, c, e⟩ := exists_universal_character_single_eq_one_add_X p I
  have c1 y : constantCoeff (χ y - 1) = 0 := by
    have : constantCoeff (χ y) = 1 := mem_closed_submonoid_of_single_mem ((constantCoeff.toMonoidHom.comp χ).eqLocusM 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp c) continuous_const) (fun i => show constantCoeff (χ _) = 1 by simp [e]) y
    simp [this]
  obtain ⟨φ, a, b⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (ofAdd (t i)) - 1) fun i => c1 _
  obtain ⟨φ', a', b'⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ (ofAdd (u (Pi.single i 1))) - 1) fun i => c1 _
  have k y : φ (χ y) = χ (ofAdd (g y.toAdd)) := mem_closed_submonoid_of_single_mem ((φ.toMonoidHom.comp χ).eqLocusM (χ.comp g.toAddMonoidHom.toMultiplicative)) (isClosed_eq (a.comp c) (c.comp g.continuous_on_pi))
    (fun i => show φ (χ _) = χ (ofAdd (g (Pi.single i 1))) by simp [e, b, gi]) y
  refine ⟨fun i z => ?_, φ, φ', a, DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := φ.comp φ') (e' := RingHom.id _) (a.comp a') continuous_id fun i => by simp [b', k, hu, e]), fun ψ ev cψ ce q i => ?_⟩
  · simpa using OrzechProperty.injective_of_surjective_endomorphism g (fun y => ⟨_, hu y⟩) (((gi i).trans z).trans (map_zero g).symm)
  · rw [b, map_sub, map_one]
    exact congrArg (· - 1) (mem_closed_submonoid_of_single_mem ((ev.toMonoidHom.comp χ).eqLocusM ψ) (isClosed_eq (ce.comp c) cψ) (fun i => show ev (χ _) = _ by simp [e, q]) _)
variable {ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]} (h : IsLocallyConstant ψ)
include h
omit [Fintype I] in
theorem mk_or (y) : ∃ n, ψ y ^ p ^ n = 1 := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).smul_const y.toAdd
  rw [zero_smul] at this
  obtain ⟨n, e⟩ := (this.eventually (h.eventually_eq 1)).exists
  refine ⟨n, ((map_pow _ _ _).symm.trans (congrArg ψ ?_)).trans (e.trans ψ.map_one)⟩
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; rfl
theorem norm_character_smul_sub_one_le (c : ℤ_[p]) (y : I → ℤ_[p]) : ‖ψ (ofAdd (c • y)) - 1‖ ≤ ‖ψ (ofAdd y) - 1‖ :=
  PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => ‖ψ (ofAdd (c • y)) - 1‖ ≤ ‖ψ (ofAdd y) - 1‖) c
    (isClosed_le ((h.continuous.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const))).sub continuous_const).norm continuous_const) fun n => by
    rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]; exact padicComplex_norm_pow_sub_one_le₂ (mk_lt (mk_or h _).choose_spec).le n
def mk_K : Submodule ℤ_[p] (I → ℤ_[p]) where
  carrier := {y | ψ (ofAdd y) = 1}
  zero_mem' := ψ.map_one
  add_mem' {a b} u v := (ψ.map_mul (ofAdd a) (ofAdd b)).trans (by rw [u, v, mul_one])
  smul_mem' c y u := by simpa [show ψ _ = 1 from u, sub_eq_zero] using norm_character_smul_sub_one_le h c y
theorem mk_to (y z : I → ℤ_[p]) (o : orderOf (ψ (ofAdd y)) ≤ orderOf (ψ (ofAdd z))) : ∃ c : ℤ_[p], y - c • z ∈ mk_K h := by
  have r w : ∃ n, orderOf (ψ w) = p ^ n := ((Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one (mk_or h w).choose_spec)).imp fun _ => And.right
  obtain ⟨a, ha⟩ := r (ofAdd y)
  obtain ⟨b, hb⟩ := r (ofAdd z)
  rw [ha, hb] at o
  obtain ⟨i, -, e⟩ := (hb ▸ IsPrimitiveRoot.orderOf (ψ (ofAdd z))).eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 (ha ▸ pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 o)))
  refine ⟨i, mul_right_cancel₀ ((Group.isUnit (ofAdd y)).map ψ).ne_zero ?_⟩
  rw [one_mul]; nth_rw 1 [← e]
  rw [← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add, Nat.cast_smul_eq_nsmul, sub_add_cancel]
theorem mk_le {y z : I → ℤ_[p]} {n : ℕ} (m : y ∈ mk_K h ⊔ Submodule.span ℤ_[p] {(p : ℤ_[p]) ^ n • z}) (l : ‖(p : ℂ_[p])‖ ≤ ‖ψ (ofAdd y) - 1‖) : ‖ψ (ofAdd y) - 1‖ ≤ ‖ψ (ofAdd z) - 1‖ ^ n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [ofAdd_add, map_mul, show ψ _ = 1 from ha, one_mul] at l ⊢
  have z1 := mk_lt (mk_or h (ofAdd z)).choose_spec
  have := norm_pow_prime_pow_sub_one_le_max z1.le n
  rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at this
  exact ((le_max_iff.1 ((norm_character_smul_sub_one_le h c _).trans this)).resolve_right (not_le.2 ((mul_lt_of_lt_one_right (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) z1).trans_le l))).trans (pow_le_pow_of_le_one (norm_nonneg _) z1.le (Nat.lt_pow_self hp.out.one_lt).le)
omit h
theorem mk_holds : FiniteOrderZerosOnWalls := by
  intro p hp I _ J _ f c d h0
  by_contra H
  have (S : Finset (I → ℤ_[p])) : ∃ ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p], IsLocallyConstant ψ ∧ (∀ y ∈ S, y ≠ 0 → ψ (ofAdd y) ≠ 1) ∧ ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ (∀ i, 1 + ev (X i) = ψ (ofAdd (Pi.single i 1))) ∧ ∑ j, c j * ev (f j) = 0 := by
    by_contra! z
    exact H ⟨(S.erase 0 : Finset (I → ℤ_[p])), fun y m => Finset.ne_of_mem_erase m, fun ψ a _ b => z ψ a fun y m n => b y (Finset.mem_erase.2 ⟨n, m⟩)⟩
  choose ψ lc ne ev ce e1 e0 using this
  let U := Ultrafilter.of (atTop : Filter (Finset (I → ℤ_[p])))
  have lo y (n : y ≠ 0) : ∀ᶠ S in U, ‖(p : ℂ_[p])‖ ≤ ‖ψ S (ofAdd y) - 1‖ := ((eventually_ge_atTop {y}).filter_mono (Ultrafilter.of_le _)).mono fun S m =>
    mk_lo _ (mk_or (lc S) _).choose_spec (ne S y (Finset.singleton_subset_iff.1 m) n)
  obtain ⟨s, t, cs, sp, tr⟩ := ultrafilter_elimination_of_generators U (fun S => mk_K (lc S)) (fun S y => orderOf (ψ S (ofAdd y))) (fun S => mk_to (lc S)) (fun i => Pi.single i 1) _ le_rfl
  obtain rfl := Finset.eq_univ_of_card s cs
  obtain ⟨t0, φ, φ', cφ, iv, q⟩ := exists_change_of_variables_eval_eq t sp
  obtain ⟨d, hd⟩ : ∃ d, ∑ j, c j * zC p (coeff d (φ' (f j))) ≠ 0 := by
    by_contra! z
    have := mk_hs (fun j => φ' (f j)) c ((zC p).toAddMonoidHom.comp ((coeff d).toAddMonoidHom.comp φ.toAddMonoidHom)) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp ((WithPiTopology.continuous_coeff ℤ_[p] d).comp cφ))
    simp only [z, zero_mul] at this
    exact h0 (by simpa [iv] using this.unique hasSum_zero)
  obtain ⟨M, M', m0, m, ex, hw⟩ := mk_fin c (fun d j => coeff d (φ' (f j))) hd
  have lt S y := mk_lt (mk_or (lc S) y).choose_spec
  have k {i j} (h : ∀ n, ∀ᶠ S in U, t i ∈ mk_K (lc S) ⊔ Submodule.span ℤ_[p] {(p : ℤ_[p]) ^ n • t j}) n : ∀ᶠ S in U, ‖ψ S (ofAdd (t i)) - 1‖ ≤ ‖ψ S (ofAdd (t j)) - 1‖ ^ n :=
    ((h n).and (lo _ (t0 i))).mono fun S z => mk_le _ z.1 z.2
  obtain ⟨d, S, d0, l⟩ := mk_dom U (fun S i => ‖ψ S (ofAdd (t i)) - 1‖) (fun S i => lt S _) (fun i => tendsto_order.2 ⟨fun r r1 => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Nat.cast_ne_zero (R := ℂ_[p]).2 hp.out.ne_zero)) r1
    refine (lo _ (smul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero (R := ℤ_[p]).2 hp.out.ne_zero)) (t0 i))).mono fun S z => lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (hn.trans_le (z.trans (mk_le (lc S) ?_ z)))
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), fun r r1 => .of_forall fun S => (lt S _).trans r1⟩)
    (fun i j n => (tr j (Finset.mem_univ j) i n).imp k fun z => k z.2) _ m0 m ex hw
  have := mk_hs (fun j => φ' (f j)) c ((ev S).comp φ).toAddMonoidHom ((ce S).comp cφ)
  have nm (e : I →₀ ℕ) : ‖((ev S).comp φ).toAddMonoidHom (monomial e 1)‖ = ∏ i, ‖ψ S (ofAdd (t i)) - 1‖ ^ e i := by
    have : monomial e (1 : ℤ_[p]) = ∏ i, X i ^ e i := by
      simpa using congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (σ := I) (R := ℤ_[p])) (MvPolynomial.monomial_eq (s := e) (a := 1))
    simp [this, q _ _ (lc S).continuous (ce S) (e1 S)]
  refine mk_sum (d := d) (by simpa [iv, e0] using this) ?_ fun e n => ?_
  · simpa [← nm] using d0
  · simpa [← nm] using l e n
end ProPGrothendieck.VirtuallySolubleAction
