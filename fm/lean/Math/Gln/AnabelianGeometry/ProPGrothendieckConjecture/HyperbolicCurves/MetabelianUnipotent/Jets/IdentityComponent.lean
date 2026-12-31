import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.FormOrder

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {h n : ℕ} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]} {z : ℂ_[p]} {ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)}
theorem padic_exp_add_of_norm_le_inv {a b : ℂ_[p]} (hp : p ≠ 2) (u : ‖a‖ ≤ (p : ℝ)⁻¹) (v : ‖b‖ ≤ (p : ℝ)⁻¹) : exp (a + b) = exp a * exp b := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ u v).2.2 (.all _ _)
theorem padic_exp_pow_of_norm_le_inv {a : ℂ_[p]} (hp : p ≠ 2) (u : ‖a‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : exp a ^ k = exp (k * a) := by
  induction k with
  | zero => simp
  | succ k i => rw [pow_succ, i, Nat.cast_succ, add_mul, one_mul, padic_exp_add_of_norm_le_inv hp (norm_mul_le_of_le_one_of_le₃ (IsUltrametricDist.norm_natCast_le_one _ k) u) u]
theorem norm_mul_le_inv_and_expSeries_bound {a : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (u : ‖a‖ * p ^ (n + 2) ≤ 1) : ‖z * a‖ ≤ (p : ℝ)⁻¹ ∧ MpB (p ^ n) (ex a) := by
  have p1 := rw_p1 (p := p)
  refine ⟨?_, boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by rwa [mul_assoc, ← pow_succ])⟩
  rw [← one_div, le_div_iff₀ (by positivity), norm_mul, mul_comm ‖z‖, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)) u
  calc _ ≤ (p : ℝ) ^ n * p := by gcongr
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ p1.le (by omega)
theorem norm_sub_mul_le_one_of_ultrametric {a b : ℂ_[p]} {r : ℝ} (r0 : 0 < r) (u : ‖a‖ * r ≤ 1) (v : ‖b‖ * r ≤ 1) : ‖a - b‖ * r ≤ 1 := (le_div_iff₀ r0).1 (ultrametric_norm_sub_le_of_le_of_le ((le_div_iff₀ r0).2 u) ((le_div_iff₀ r0).2 v))
theorem norm_sub_mul_le_one_trans {a b c : ℂ_[p]} {r : ℝ} (r0 : 0 < r) (u : ‖a - b‖ * r ≤ 1) (v : ‖b - c‖ * r ≤ 1) : ‖a - c‖ * r ≤ 1 := by
  simpa using norm_sub_mul_le_one_of_ultrametric (b := c - b) r0 u (by rwa [norm_sub_rev])
variable (l n z ψ) in
def isIdentityComponentPoint : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → ψ.1 u = exp (z * l u)
theorem isIdentityComponentPoint_mono {m : ℕ} (o : isIdentityComponentPoint n l z ψ) (le : n ≤ m) : isIdentityComponentPoint m l z ψ := ⟨o.1.trans (pow_le_pow_right₀ rw_p1.le le), fun u a =>
  o.2 u (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rw_p1.le (by omega)) (norm_nonneg _)) a)⟩
theorem isExponentialOnLine_of_isIdentityComponentPoint (hl : IsBoundedHom ⊤ l) (o : isIdentityComponentPoint n l z ψ) : IsExponentialOnLine l n z ψ := ⟨o.1, fun u _ => by
  have e : ∀ k : ℕ, ψ.1 (u ^ k) = ψ.1 u ^ k := fun k => by
    induction k with
    | zero => simpa using ψ.2.1.2.2.1
    | succ k i => rw [pow_succ, pow_succ, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, i]
  have w := (map_pow_and_exp_pow_of_isBoundedHom hl (z := 0) (by simpa using k2_p0 (p := p)) (u := u) trivial (p ^ (n + 2))).1
  rw [← e, o.2 _ (by
    rw [w, norm_mul, Nat.cast_pow, norm_pow, mp_norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (one_pos.trans rw_p1).ne', one_pow, one_mul]; exact hl.2 u trivial), w]
  congr 1; push_cast; ring⟩
theorem norm_le_one_of_isExponentialOnLine (hl : IsBoundedHom ⊤ l) (o : IsExponentialOnLine l n z ψ) (u : Y.Q) : ‖ψ.1 u‖ ≤ 1 := by
  have := (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_prime_pow_mul_mul_le_inv o.1 (hl.2 u trivial))).2
  rwa [← o.2 u trivial, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
theorem isValueSeriesSum_value_mul_series (a : Y.Q) {f : ℂ_[p]⟦X⟧} (b : MpB (p ^ n) f) : isValueSeriesSum n l fun z (ψ : CharacterSpace₂ p ⊤) => ψ.1 a * sv f z := ⟨Unit, inferInstance, fun _ => ⟨a, trivial⟩, fun _ => f, fun _ => b, fun _ _ _ => by simp⟩
theorem isValueSeriesSum_const (c : ℂ_[p]) : isValueSeriesSum n l fun _ (_ : CharacterSpace₂ p ⊤) => c := by simpa only [mp_C, fun ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) => ψ.2.1.2.2.1, one_mul] using isValueSeriesSum_value_mul_series (l := l) 1 (overconvergent_C (ρ := p ^ n) c)
variable (l n) in
def levelFunctionRing₂ : Subring (ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q) → ℂ_[p]) where
  carrier := {F | isValueSeriesSum n l F}
  zero_mem' := isValueSeriesSum_const 0
  one_mem' := isValueSeriesSum_const 1
  neg_mem' := fun ⟨I, _, a, f, b, e⟩ => ⟨I, inferInstance, a, -f, fun k => boundedBeyondRadius_neg (b k), fun z ψ o => by simp [e z ψ o, mp_neg]⟩
  add_mem' := fun ⟨_, _, a, f, b, e⟩ ⟨_, _, a', f', b', e'⟩ => ⟨_, inferInstance, Sum.elim a a', Sum.elim f f', Sum.rec b b', fun z ψ o => by simp [e z ψ o, e' z ψ o]⟩
  mul_mem' := fun ⟨I, _, a, f, b, e⟩ ⟨I', _, a', f', b', e'⟩ => ⟨I × I', inferInstance, fun k => a k.1 * a' k.2, fun k => f k.1 * f' k.2, fun k => boundedBeyondRadius_mul (by positivity) (b _) (b' _), fun z ψ o => by
    simp only [Pi.mul_apply, e z ψ o, e' z ψ o, Finset.sum_mul_sum, Fintype.sum_prod_type, seriesValue_mul₂ o.1 (b _) (b' _), Subgroup.coe_mul, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, mul_mul_mul_comm]⟩
theorem mem_levelFunctionRing_iff_isValueSeriesSum {F} : F ∈ levelFunctionRing₂ n l ↔ isValueSeriesSum n l F := Iff.rfl
variable (l) in
abbrev identityComponentPoints₂ : Type := {q : ℂ_[p] × CharacterSpace₂ p (⊤ : Subgroup Y.Q) // ∃ n, isIdentityComponentPoint n l q.1 q.2}
variable (l) in
def identityComponentFunctions₂ : Subring (identityComponentPoints₂ l → ℂ_[p]) where
  carrier := {F | ∀ n, ∃ F' ∈ levelFunctionRing₂ n l, ∀ q : identityComponentPoints₂ l, isIdentityComponentPoint n l q.1.1 q.1.2 → F q = F' q.1.1 q.1.2}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
  one_mem' _ := ⟨1, one_mem _, fun _ _ => rfl⟩
  neg_mem' a n := let ⟨_, m, e⟩ := a n; ⟨_, neg_mem m, fun q o => congrArg Neg.neg (e q o)⟩
  add_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, add_mem m m', fun q o => congrArg₂ (· + ·) (e q o) (e' q o)⟩
  mul_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, mul_mem m m', fun q o => congrArg₂ (· * ·) (e q o) (e' q o)⟩
theorem mem_identityComponentFunctions_of_isValueSeriesSum {F} (H : ∀ n, isValueSeriesSum n l F) : (fun q : identityComponentPoints₂ l => F q.1.1 q.1.2) ∈ identityComponentFunctions₂ l := fun n => ⟨F, H n, fun _ _ => rfl⟩
variable (hl : IsBoundedHom ⊤ l) {F : identityComponentPoints₂ l → ℂ_[p]}
include hl
theorem exists_series_sum_of_mem_identityComponentFunctions (m : F ∈ identityComponentFunctions₂ l) (n : ℕ) : ∃ (s : ℕ) (a : Fin s → (⊤ : Subgroup Y.Q)) (f : Fin s → ℂ_[p]⟦X⟧) (R M : ℝ), p ^ n < R ∧ (∀ k, Bd R M (f k)) ∧
    ∀ q : identityComponentPoints₂ l, isIdentityComponentPoint n l q.1.1 q.1.2 → F q = ∑ k, q.1.2.1 (a k) * sv (f k) q.1.1 := by
  obtain ⟨_, m', e'⟩ := m n
  obtain ⟨I, _, a, f, b, e⟩ := mem_levelFunctionRing_iff_isValueSeriesSum.1 m'
  obtain ⟨s, a', f', R, M, r, b', w⟩ := exists_common_radius_character_series_sum n a 1 f b
  exact ⟨s, a', f', R, M, r, b', fun q o => by rw [e' q o, e _ _ (isExponentialOnLine_of_isIdentityComponentPoint hl o), w]; simp⟩
theorem bounded_of_mem_identityComponentFunctions (m : F ∈ identityComponentFunctions₂ l) (n : ℕ) : ∃ K : ℝ, ∀ q : identityComponentPoints₂ l, isIdentityComponentPoint n l q.1.1 q.1.2 → ‖F q‖ ≤ K := by
  obtain ⟨s, a, f, R, M, r, b, e⟩ := exists_series_sum_of_mem_identityComponentFunctions hl m n
  exact ⟨∑ _ : Fin s, M, fun q o => e q o ▸ norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le_one_of_le₃ (norm_le_one_of_isExponentialOnLine hl (isExponentialOnLine_of_isIdentityComponentPoint hl o) _) (mp_le (b k) (o.1.trans r.le))⟩
theorem exists_germ_of_mem_identityComponentFunctions {pt : ℂ_[p] → identityComponentPoints₂ l} (hp : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (m : F ∈ identityComponentFunctions₂ l) :
    ∃ g ∈ ExponentialSumRing (Set.range l), (g, F ∘ pt) ∈ k2T p ∧ (g = 0 → F = 0) := by
  classical
  have p1 := rw_p1 (p := p)
  have r2 : ∀ n : ℕ, (p : ℝ)⁻¹ ≤ p ^ n := fun n => (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  choose s a f R M r b e using exists_series_sum_of_mem_identityComponentFunctions hl m
  have G : ∀ n, (∑ k, ex (l (a n k)) * f n k, F ∘ pt) ∈ k2T p := fun n => by
    have := sum_mem (t := Finset.univ) fun k _ => mul_mem (exp_mem_seriesOnDisc (hl.2 (a n k) trivial))
      (show (f n k, sv (f n k)) ∈ k2T p from ⟨⟨_, series_bounded_mono (b n k) k2_p0.le ((r2 n).trans (r n).le) le_rfl⟩, fun _ _ => rfl⟩)
    obtain ⟨u, v⟩ := this
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Finset.sum_apply, Pi.mul_apply] at u v
    refine ⟨u, fun z o => (v z o).trans ?_⟩
    simp only [Function.comp_apply, e n (pt z) ⟨by rw [(hp z o).1]; exact o.le.trans (r2 n), fun u _ => by rw [(hp z o).1, (hp z o).2]⟩, hp z o]
  have G' := fun n => seriesOnDisc_fst_eq (G 0) (G n) fun _ _ => rfl
  refine ⟨_, Subring.subset_closure fun ρ => ?_, G 0, fun o => funext fun q => ?_⟩
  · obtain ⟨n, n2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop |ρ|).exists
    exact ⟨_, fun k => ⟨l (a n k), _, rfl⟩, f n, M n, fun k i => le_trans (by rw [← abs_pow]; gcongr; exact le_abs_self _)
      (series_bounded_mono (b n k) (abs_nonneg ρ) (n2.trans (r n).le) le_rfl i), G' n⟩
  obtain ⟨n, w⟩ := q.2
  have E := exponentialRelationSplits_holds p _ _ _ _ _ _ (r (n + 2)) (b (n + 2)) ((G' (n + 2)).symm.trans o)
  rw [e _ q (isIdentityComponentPoint_mono w (n.le_add_right 2))]
  have b' := fun k => overconvergent_of_bound (b (n + 2) k) ((pow_le_pow_right₀ p1.le (n.le_add_right 2)).trans_lt (r _))
  generalize f (n + 2) = f at E b'
  generalize a (n + 2) = a at E
  refine Finset.sum_cancels_of_partition_cancels ⟨fun k k' => ‖l (a k) - l (a k')‖ * p ^ (n + 2) ≤ 1, by simp, fun y => by rwa [norm_sub_rev], norm_sub_mul_le_one_trans (by positivity)⟩ fun k₀ _ => ?_
  have := congrArg (fun g => q.1.2.1 (a k₀) * sv (ex (-l (a k₀)) * g) q.1.1) (E (l (a k₀)))
  simp only [Finset.mul_sum, ← mul_assoc, ← expSeries_add₂, neg_add_eq_sub, mul_zero, mp_zero] at this
  rw [seriesValue_sum w.1 _ fun k y => boundedBeyondRadius_mul (by positivity) (norm_mul_le_inv_and_expSeries_bound w.1 (Finset.mem_filter.1 y).2).2 (b' k), Finset.mul_sum] at this
  refine Eq.trans (Finset.sum_congr (by congr) fun k y => ?_) this
  have y := (Finset.mem_filter.1 y).2
  have v : l ((a k₀ : Y.Q)⁻¹ * a k) = l (a k) - l (a k₀) := by rw [trivial_cocycle_map_mul hl.1 trivial trivial, additive_cocycle_inv hl.1 trivial, neg_add_eq_sub]
  rw [seriesValue_mul₂ w.1 (norm_mul_le_inv_and_expSeries_bound w.1 y).2 (b' k), mp_ex, ← v, ← w.2 _ (v ▸ y), ← mul_assoc, ← (cocycle_continuous_and_map_mul q.1.2.2.1).2.2.2.2.1, mul_inv_cancel_left]
variable (S : NodalCurveWithGroup p Y.Q Y.g) (fr : Y.IsSurfaceSystemOf ⊤ x) (i : Ix h)
include S fr i
theorem exists_indicator_isIdentityComponentPoint (n : ℕ) : ∃ E ∈ levelFunctionRing₂ n l, ∀ z ψ, IsExponentialOnLine l n z ψ → (isIdentityComponentPoint n l z ψ → E z ψ = 1) ∧ (¬ isIdentityComponentPoint n l z ψ → E z ψ = 0) := by
  obtain ⟨N, -, k⟩ := koszulCocycle_eq_series_on_small_subgroup characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup hl i i n
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ N.toSubgroup)
  have : ∀ q : Y.Q ⧸ N.toSubgroup, ∃ a, ‖-l a‖ * p ^ (n + 2) ≤ 1 ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → u = q → a⁻¹ * u ∈ N := fun q => by
    by_cases o : ∃ a, ‖l a‖ * p ^ (n + 2) ≤ 1 ∧ a = q
    · exact o.imp fun a w => ⟨by simpa using w.1, fun u _ e => QuotientGroup.eq.1 (w.2.trans e.symm)⟩
    · exact ⟨1, by simp [dp_one hl.1], fun u a b => (o ⟨u, a, b⟩).elim⟩
  choose a a1 a2 using this
  refine ⟨_, prod_mem (t := Finset.univ) fun q _ => mul_mem (mem_levelFunctionRing_iff_isValueSeriesSum.2 (isValueSeriesSum_const ((p ^ (n + 2) : ℕ) : ℂ_[p])⁻¹)) (sum_mem (t := Finset.range (p ^ (n + 2))) fun i _ =>
    pow_mem (mem_levelFunctionRing_iff_isValueSeriesSum.2 (isValueSeriesSum_value_mul_series (a q) (norm_mul_le_inv_and_expSeries_bound (z := 0) (by simp) (a1 q)).2)) i), fun z ψ o => ?_⟩
  simp only [Finset.prod_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, mp_ex]
  have s := fun q => (norm_mul_le_inv_and_expSeries_bound o.1 (a1 q)).1
  have s' : ∀ q, ‖z * l (a q)‖ ≤ (p : ℝ)⁻¹ := fun q => by simpa using s q
  have e : ∀ q, exp (z * l (a q)) * exp (z * -l (a q)) = 1 := fun q => by rw [← padic_exp_add_of_norm_le_inv Y.odd (s' q) (s q)]; simp
  refine ⟨fun w => Finset.prod_eq_one fun q _ => ?_, fun w => ?_⟩
  · rw [w.2 _ (by simpa using a1 q), e]
    simp [(Fact.out : p.Prime).ne_zero]
  obtain ⟨u, u1, u2⟩ : ∃ u, ‖l u‖ * p ^ (n + 2) ≤ 1 ∧ ψ.1 u ≠ exp (z * l u) := by simpa [isIdentityComponentPoint, o.1] using w
  refine Finset.prod_eq_zero (Finset.mem_univ (u : Y.Q ⧸ N.toSubgroup)) (mul_eq_zero_of_right _ ?_)
  rw [geom_sum_eq fun y => u2 ?_, mul_pow, o.2 _ trivial, mul_assoc, ← Nat.cast_pow, ← padic_exp_pow_of_norm_le_inv Y.odd (s' _), ← mul_pow, e, one_pow, sub_self, zero_div]
  have v : l ((a u)⁻¹ * u) = l u - l (a u) := by rw [trivial_cocycle_map_mul hl.1 trivial trivial, additive_cocycle_inv hl.1 trivial, neg_add_eq_sub]
  obtain ⟨_, -, k⟩ := k _ (a2 _ u u1 rfl)
  rw [← mul_inv_cancel_left (a u) u, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, (k z ψ o).1, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one y) (y.trans (e _).symm), trivial_cocycle_map_mul hl.1 (a := a u) trivial trivial, mul_add,
    padic_exp_add_of_norm_le_inv Y.odd (s' _) (v ▸ (norm_mul_le_inv_and_expSeries_bound o.1 (norm_sub_mul_le_one_of_ultrametric (pow_pos (one_pos.trans rw_p1) _) u1 (by simpa using a1 u))).1)]
theorem mem_identityComponentFunctions_of_uniform_limit (H : ∀ n, ∀ ε > (0 : ℝ), ∃ F' ∈ identityComponentFunctions₂ l, ∀ q : identityComponentPoints₂ l, isIdentityComponentPoint n l q.1.1 q.1.2 → ‖F' q - F q‖ ≤ ε) : F ∈ identityComponentFunctions₂ l := fun n => by
  classical
  have p1 := rw_p1 (p := p)
  obtain ⟨E, e1, e2⟩ := exists_indicator_isIdentityComponentPoint hl S fr i (n + 1)
  choose G g1 g2 using fun k : ℕ => H (n + 1) _ (Nat.one_div_pos_of_nat (n := k))
  choose G' g3 g4 using fun k => g1 k (n + 1)
  obtain ⟨I, _, a, g, b, e⟩ := valueSeriesSum_uniform_limit fr hl (characterDiscOfFreeGroup_holds p Y S _ h x fr characteristic_top_surfaceGroup).1 characteristic_top_surfaceGroup (φ := fun z ψ => if o : isIdentityComponentPoint (n + 1) l z ψ then F ⟨(z, ψ), _, o⟩ else 0) (fun k => mem_levelFunctionRing_iff_isValueSeriesSum.1 (mul_mem e1 (g3 k)))
    (fun _ _ => Nat.one_div_le_one_div) tendsto_one_div_add_atTop_nhds_zero_nat fun k z ψ o => by
      split_ifs with w
      · simpa only [Pi.mul_apply, (e2 z ψ o).1 w, one_mul, g4 k ⟨(z, ψ), _, w⟩ w] using g2 k ⟨(z, ψ), _, w⟩ w
      · simp only [Pi.mul_apply, (e2 z ψ o).2 w, zero_mul, sub_self, norm_zero]; positivity
  have lt : (p : ℝ) ^ n < p ^ (n + 1) := pow_lt_pow_right₀ p1 n.lt_succ_self
  refine ⟨fun z ψ => ∑ k, ψ.1 (a k) * sv (g k) z, mem_levelFunctionRing_iff_isValueSeriesSum.2 ⟨I, _, a, g, fun k => overconvergent_of_bound (b k).choose_spec lt, fun _ _ _ => rfl⟩, fun q o => ?_⟩
  have o' := isIdentityComponentPoint_mono o n.le_succ
  exact (dif_pos o').symm.trans (e _ _ (isExponentialOnLine_of_isIdentityComponentPoint hl o') (o.1.trans_lt lt))
end ProPGrothendieck.HyperbolicCurves
