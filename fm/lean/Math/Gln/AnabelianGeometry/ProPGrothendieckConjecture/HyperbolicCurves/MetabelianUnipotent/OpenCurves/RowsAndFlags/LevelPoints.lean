import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.FreeProPBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
variable {p : ℕ} [Fact p.Prime] {Y : rfG p} {n : ℕ} {l : Y.Q → ℂ_[p]} {z : ℂ_[p]} {ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)}
theorem levelPoint_uniform_limit_series_expansion (hb : IsBoundedHom ⊤ l) {F : ℕ → ℂ_[p] → CharacterSpace₂ p ⊤ → ℂ_[p]} {φ : ℂ_[p] → CharacterSpace₂ p ⊤ → ℂ_[p]}
    (H : ∀ k, isAnalyticCharacterSum l n (F k)) {ε : ℕ → ℝ} (an : Antitone ε) (t : Tendsto ε atTop (nhds 0)) (B : ∀ k z ψ, IsExponentialOnLine l n z ψ → ‖F k z ψ - φ z ψ‖ ≤ ε k) :
    ∃ (I : Type) (_ : Fintype I) (A : I → (⊤ : Subgroup Y.Q)) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ z ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  have p0 : (0 : ℝ) < p ^ n := pow_pos (one_pos.trans rw_p1) n
  choose A a1 using fun b : Fin (Y.r + 1) → Fin (p ^ (n + 2)) => show ∃ u : (⊤ : Subgroup Y.Q), ∀ ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), ψ.1 u = ∏ i, ψ.1 (Y.x i) ^ (b i : ℕ) from
    (exists_character_eq_inv_monomial (p := p) (O := ⊤) (x := Y.x) (fun _ => trivial) (b ·)).elim fun u e => ⟨u⁻¹, fun ψ => (eq_inv_of_mul_eq_one_left (cocycle_inv₂ ψ.2.1 u.2).1).trans (by rw [e _ ψ.2.1, inv_inv])⟩
  choose g bd e using fun k => isAnalyticCharacterSum_normal_form exponentialLogarithm_ec_holds Y.odd Y.r1 Y.fr hb (H k)
  obtain ⟨C, hC⟩ : ∃ C, C = ((p : ℝ) ^ (n + 2)) ^ (Y.r + 1) := ⟨_, rfl⟩
  have nr : ‖((p : ℂ_[p]) ^ n)⁻¹‖ = p ^ n := by rw [norm_inv, norm_pow, padicComplex_norm_prime₆, inv_pow, inv_inv]
  have c : ∀ b k j, k ≤ j → Bd (p ^ n) (C * ε k) (g k b - g j b) := fun b k j le => by
    obtain ⟨R, hR, N, w⟩ := boundedBeyondRadius_sub p0.le (bd k b) (bd j b)
    have := mp_max w (nr.trans_lt hR) fun y hy => norm_coeff_le_of_character_sum_le exponentialLogarithm_ec_holds Y.odd Y.r1 Y.fr hb (hy.trans nr.le) (fun b => sv (g k b - g j b) y) (M := ε k) (fun χ o => by
      have := SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ (B k y χ o) ((B j y χ o).trans (an le))
      rw [sub_sub_sub_cancel_right, e k y χ o, e j y χ o, ← Finset.sum_sub_distrib] at this
      simpa only [seriesValue_sub o.1 (bd k _) (bd j _), mul_sub] using this) b
    rwa [nr, ← hC] at this
  have t' : Tendsto (fun k => C * ε k) atTop (nhds 0) := by simpa using t.const_mul C
  choose G hG using fun b i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => coeff i (g k b)) (fun k => C * ε k / (p ^ n) ^ i)
    (fun k j le => by rw [dist_eq_norm, ← map_sub, le_div_iff₀ (by positivity)]; exact c b k j le i) (by simpa using t'.div_const _))
  have d : ∀ b k, Bd (p ^ n) (C * ε k) (g k b - .mk (G b)) := fun b k i => by
    rw [map_sub, coeff_mk]
    exact le_of_tendsto (((hG b i).const_sub _).norm.mul_const _) ((eventually_ge_atTop k).mono fun j le => by simpa only [map_sub] using c b k j le i)
  have f : ∀ b, ∃ M, Bd (p ^ n) M (.mk (G b)) := fun b => by
    obtain ⟨R, hR, N, w⟩ := bd 0 b
    exact ⟨_, by simpa using series_bounded_sub p0.le (series_bounded_mono w p0.le hR.le (le_max_left N (C * ε 0))) (series_bounded_mono (d b 0) p0.le le_rfl (le_max_right _ _))⟩
  refine ⟨_, inferInstance, A, _, f, fun z ψ o hz => tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => B k z ψ o) t)) ?_⟩
  simp only [fun k => e k z ψ o, a1]
  refine tendsto_finsetSum _ fun b _ => (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t')).const_mul _
  rw [← seriesValue_sub le_rfl (boundedBeyondRadius_mono (bd k b) o.1) (overconvergent_of_bound (f b).choose_spec hz)]
  exact mp_le (d b k) o.1
theorem vnR_yv_of_Hb (hl : IsBoundedHom ⊤ l) {X : ClosedCurveField p} (A : Cu X Y.Q) (j) (V : A.P) : isAnalyticCharacterSum l n fun _ (ψ : CharacterSpace₂ p ⊤) => A.yv ⊤ Y.x ψ.1 V j := by
  have cr' := corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds
  have hp := Y.odd
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  have mπ := A.mp
  obtain ⟨s, a, f, N', hN', k1, k⟩ := exponentialLocus_of_charactersFromValues exponentialLogarithm_ec_holds p _ _ _ _ hp Y.r1 Y.fr l j n hl
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_le_openSubgroup N'
  have sb := functionRing_pull mπ N.toSubgroup
  obtain ⟨w, a1, a2⟩ := exists_norm_between_prime_pow (p := p) n
  have a0 : 0 < ‖w‖ := lt_trans (by positivity) a1
  have c2 : ∀ i, IsBoundedSeriesCocycle N.toSubgroup l (p ^ (n + 1)) 1 fun u => f u i := fun i => ⟨twistedCocycle_mono hl.1 (hN.trans hN'), fun d => (k1 i d).mono (hN.trans hN'), fun u q =>
    ⟨by rw [mul_assoc, ← pow_succ]; exact ((k u (hN' (hN q))).2.1 (hN q)).1, (k u (hN' (hN q))).1 i, fun v q' => congrFun (((k u (hN' (hN q))).2.1 (hN q)).2 v (hN' (hN q'))) i⟩⟩
  choose E hE hE' using fun i => exists_series_eq_corner_pullback sb cr' hp V.2 le_rfl an_holds₃ (c2 i) (norm_pos_iff.1 a0) a2
  refine ⟨_, inferInstance, a, E, fun i => overconvergent_of_bound (hE i).choose_spec a1, fun z ψ ov => ?_⟩
  · have hz := ov.1.trans_lt a1
    have q := fun u (h : u ∈ N) => ((k u (hN' (hN h))).2.2 z ψ ov).imp_left (· (hN h))
    have z0 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup (fun u => exp (z * l u)) 0 := ⟨(ψ.2.1.1.mono (hN.trans hN')).congr fun u h => (q u h).1.symm, continuousOn_const, (q 1 N.one_mem').1.symm.trans ψ.2.1.2.2.1,
      fun u h v h' => ⟨by simp only [← (q u h).1, ← (q v h').1, ← (q _ (mul_mem h h')).1]; exact (ψ.2.1.2.2.2 u (hN' (hN h)) v (hN' (hN h'))).1, by simp⟩⟩
    exact (corner_pullback_congr sb cr' hp V.2 (N := N) q).trans ((corner_pullback_sum sb cr' hp V.2 le_rfl _ _ z0 fun i _ => twistedCocycle_of_isBoundedSeriesCocycle (c2 i) (hz.trans a2)).2.trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (hE' i z hz).symm))
variable (l n z ψ) in
def isLevelPointIdentityComponent : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → ψ.1 u = exp (z * l u)
theorem isLevelPointIdentityComponent_le {m : ℕ} (o : isLevelPointIdentityComponent n l z ψ) (le : n ≤ m) : isLevelPointIdentityComponent m l z ψ := ⟨o.1.trans (pow_le_pow_right₀ rw_p1.le le), fun u a =>
  o.2 u (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rw_p1.le (by omega)) (norm_nonneg _)) a)⟩
theorem Ow_of_isLevelPointIdentityComponent (hl : IsBoundedHom ⊤ l) (o : isLevelPointIdentityComponent n l z ψ) : IsExponentialOnLine l n z ψ := ⟨o.1, fun u _ => by
  have e : ∀ k : ℕ, ψ.1 (u ^ k) = ψ.1 u ^ k := fun k => by
    induction k with
    | zero => simpa using ψ.2.1.2.2.1
    | succ k i => rw [pow_succ, pow_succ, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, i]
  have w := (map_pow_and_exp_pow_of_isBoundedHom hl (z := 0) (by simpa using k2_p0 (p := p)) (u := u) trivial (p ^ (n + 2))).1
  rw [← e, o.2 _ (by
    rw [w, norm_mul, Nat.cast_pow, norm_pow, mp_norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (one_pos.trans rw_p1).ne', one_pow, one_mul]; exact hl.2 u trivial), w]
  congr 1; push_cast; ring⟩
theorem norm_le_one_of_isExponentialOnLine₂ (hl : IsBoundedHom ⊤ l) (o : IsExponentialOnLine l n z ψ) (u : Y.Q) : ‖ψ.1 u‖ ≤ 1 := by
  have := (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_prime_pow_mul_mul_le_inv o.1 (hl.2 u trivial))).2
  rwa [← o.2 u trivial, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
theorem isAnalyticCharacterSum_mul_series (a : Y.Q) {f : ℂ_[p]⟦X⟧} (b : MpB (p ^ n) f) : isAnalyticCharacterSum l n fun z (ψ : CharacterSpace₂ p ⊤) => ψ.1 a * sv f z := ⟨Unit, inferInstance, fun _ => ⟨a, trivial⟩, fun _ => f, fun _ => b, fun _ _ _ => by simp⟩
theorem isAnalyticCharacterSum_const (c : ℂ_[p]) : isAnalyticCharacterSum l n fun _ (_ : CharacterSpace₂ p ⊤) => c := by simpa only [mp_C, fun ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) => ψ.2.1.2.2.1, one_mul] using isAnalyticCharacterSum_mul_series (l := l) 1 (overconvergent_C (ρ := p ^ n) c)
variable (l n) in
def levelCharacterFunctionRing : Subring (ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q) → ℂ_[p]) where
  carrier := {F | isAnalyticCharacterSum l n F}
  zero_mem' := isAnalyticCharacterSum_const 0
  one_mem' := isAnalyticCharacterSum_const 1
  neg_mem' := fun ⟨I, _, a, f, b, e⟩ => ⟨I, inferInstance, a, -f, fun k => boundedBeyondRadius_neg (b k), fun z ψ o => by simp [e z ψ o, mp_neg]⟩
  add_mem' := fun ⟨_, _, a, f, b, e⟩ ⟨_, _, a', f', b', e'⟩ => ⟨_, inferInstance, Sum.elim a a', Sum.elim f f', Sum.rec b b', fun z ψ o => by simp [e z ψ o, e' z ψ o]⟩
  mul_mem' := fun ⟨I, _, a, f, b, e⟩ ⟨I', _, a', f', b', e'⟩ => ⟨I × I', inferInstance, fun k => a k.1 * a' k.2, fun k => f k.1 * f' k.2, fun k => boundedBeyondRadius_mul (by positivity) (b _) (b' _), fun z ψ o => by
    simp only [Pi.mul_apply, e z ψ o, e' z ψ o, Finset.sum_mul_sum, Fintype.sum_prod_type, seriesValue_mul₂ o.1 (b _) (b' _), Subgroup.coe_mul, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, mul_mul_mul_comm]⟩
theorem levelCharacterFunctionRing_mem {F} : F ∈ levelCharacterFunctionRing n l ↔ isAnalyticCharacterSum l n F := Iff.rfl
variable (l) in
abbrev identityComponentPoints : Type := {q : ℂ_[p] × CharacterSpace₂ p (⊤ : Subgroup Y.Q) // ∃ n, isLevelPointIdentityComponent n l q.1 q.2}
variable (l) in
def identityComponentFunctions : Subring (identityComponentPoints l → ℂ_[p]) where
  carrier := {F | ∀ n, ∃ F' ∈ levelCharacterFunctionRing n l, ∀ q : identityComponentPoints l, isLevelPointIdentityComponent n l q.1.1 q.1.2 → F q = F' q.1.1 q.1.2}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
  one_mem' _ := ⟨1, one_mem _, fun _ _ => rfl⟩
  neg_mem' a n := let ⟨_, m, e⟩ := a n; ⟨_, neg_mem m, fun q o => congrArg Neg.neg (e q o)⟩
  add_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, add_mem m m', fun q o => congrArg₂ (· + ·) (e q o) (e' q o)⟩
  mul_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, mul_mem m m', fun q o => congrArg₂ (· * ·) (e q o) (e' q o)⟩
theorem identityComponentFunctions_of {F} (H : ∀ n, isAnalyticCharacterSum l n F) : (fun q : identityComponentPoints l => F q.1.1 q.1.2) ∈ identityComponentFunctions l := fun n => ⟨F, H n, fun _ _ => rfl⟩
variable (hl : IsBoundedHom ⊤ l) {F : identityComponentPoints l → ℂ_[p]}
include hl
theorem identityComponentFunctions_form (m : F ∈ identityComponentFunctions l) (n : ℕ) : ∃ (s : ℕ) (a : Fin s → (⊤ : Subgroup Y.Q)) (f : Fin s → ℂ_[p]⟦X⟧) (R M : ℝ), p ^ n < R ∧ (∀ k, Bd R M (f k)) ∧
    ∀ q : identityComponentPoints l, isLevelPointIdentityComponent n l q.1.1 q.1.2 → F q = ∑ k, q.1.2.1 (a k) * sv (f k) q.1.1 := by
  obtain ⟨_, m', e'⟩ := m n
  obtain ⟨I, _, a, f, b, e⟩ := levelCharacterFunctionRing_mem.1 m'
  obtain ⟨s, a', f', R, M, r, b', w⟩ := exists_common_radius_character_series_sum n a 1 f b
  exact ⟨s, a', f', R, M, r, b', fun q o => by rw [e' q o, e _ _ (Ow_of_isLevelPointIdentityComponent hl o), w]; simp⟩
theorem identityComponentFunctions_bd (m : F ∈ identityComponentFunctions l) (n : ℕ) : ∃ K : ℝ, ∀ q : identityComponentPoints l, isLevelPointIdentityComponent n l q.1.1 q.1.2 → ‖F q‖ ≤ K := by
  obtain ⟨s, a, f, R, M, r, b, e⟩ := identityComponentFunctions_form hl m n
  exact ⟨∑ _ : Fin s, M, fun q o => e q o ▸ norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le_one_of_le₃ (norm_le_one_of_isExponentialOnLine₂ hl (Ow_of_isLevelPointIdentityComponent hl o) _) (mp_le (b k) (o.1.trans r.le))⟩
theorem identityComponentFunctions_germ {pt : ℂ_[p] → identityComponentPoints l} (hp : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (m : F ∈ identityComponentFunctions l) :
    ∃ g ∈ ExponentialSumRing (Set.range l), (g, F ∘ pt) ∈ k2T p ∧ (g = 0 → F = 0) := by
  classical
  have p1 := rw_p1 (p := p)
  have r2 : ∀ n : ℕ, (p : ℝ)⁻¹ ≤ p ^ n := fun n => (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  choose s a f R M r b e using identityComponentFunctions_form hl m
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
  rw [e _ q (isLevelPointIdentityComponent_le w (n.le_add_right 2))]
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
theorem exists_indicator_isLevelPointIdentityComponent (n : ℕ) : ∃ E ∈ levelCharacterFunctionRing n l, ∀ z ψ, IsExponentialOnLine l n z ψ → (isLevelPointIdentityComponent n l z ψ → E z ψ = 1) ∧ (¬ isLevelPointIdentityComponent n l z ψ → E z ψ = 0) := by
  obtain ⟨_, _, _, N, -, -, k⟩ := exponentialLocus_of_charactersFromValues exponentialLogarithm_ec_holds p _ _ _ _ Y.odd Y.r1 Y.fr l 0 n hl
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ N.toSubgroup)
  have : ∀ q : Y.Q ⧸ N.toSubgroup, ∃ a, ‖-l a‖ * p ^ (n + 2) ≤ 1 ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → u = q → a⁻¹ * u ∈ N := fun q => by
    by_cases o : ∃ a, ‖l a‖ * p ^ (n + 2) ≤ 1 ∧ a = q
    · exact o.imp fun a w => ⟨by simpa using w.1, fun u _ e => QuotientGroup.eq.1 (w.2.trans e.symm)⟩
    · exact ⟨1, by simp [dp_one hl.1], fun u a b => (o ⟨u, a, b⟩).elim⟩
  choose a a1 a2 using this
  refine ⟨_, prod_mem (t := Finset.univ) fun q _ => mul_mem (levelCharacterFunctionRing_mem.2 (isAnalyticCharacterSum_const ((p ^ (n + 2) : ℕ) : ℂ_[p])⁻¹)) (sum_mem (t := Finset.range (p ^ (n + 2))) fun i _ =>
    pow_mem (levelCharacterFunctionRing_mem.2 (isAnalyticCharacterSum_mul_series (a q) (norm_mul_le_inv_and_expSeries_bound (z := 0) (by simp) (a1 q)).2)) i), fun z ψ o => ?_⟩
  simp only [Finset.prod_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, mp_ex]
  have s := fun q => (norm_mul_le_inv_and_expSeries_bound o.1 (a1 q)).1
  have s' : ∀ q, ‖z * l (a q)‖ ≤ (p : ℝ)⁻¹ := fun q => by simpa using s q
  have e : ∀ q, exp (z * l (a q)) * exp (z * -l (a q)) = 1 := fun q => by rw [← padic_exp_add_of_norm_le_inv Y.odd (s' q) (s q)]; simp
  refine ⟨fun w => Finset.prod_eq_one fun q _ => ?_, fun w => ?_⟩
  · rw [w.2 _ (by simpa using a1 q), e]
    simp [(Fact.out : p.Prime).ne_zero]
  obtain ⟨u, u1, u2⟩ : ∃ u, ‖l u‖ * p ^ (n + 2) ≤ 1 ∧ ψ.1 u ≠ exp (z * l u) := by simpa [isLevelPointIdentityComponent, o.1] using w
  refine Finset.prod_eq_zero (Finset.mem_univ (u : Y.Q ⧸ N.toSubgroup)) (mul_eq_zero_of_right _ ?_)
  rw [geom_sum_eq fun y => u2 ?_, mul_pow, o.2 _ trivial, mul_assoc, ← Nat.cast_pow, ← padic_exp_pow_of_norm_le_inv Y.odd (s' _), ← mul_pow, e, one_pow, sub_self, zero_div]
  have v : l ((a u)⁻¹ * u) = l u - l (a u) := by rw [trivial_cocycle_map_mul hl.1 trivial trivial, additive_cocycle_inv hl.1 trivial, neg_add_eq_sub]
  rw [← mul_inv_cancel_left (a u) u, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, ((k _ trivial).2.2 z ψ o).1 (a2 _ u u1 rfl), mul_right_cancel₀ (right_ne_zero_of_mul_eq_one y) (y.trans (e _).symm), trivial_cocycle_map_mul hl.1 (a := a u) trivial trivial, mul_add,
    padic_exp_add_of_norm_le_inv Y.odd (s' _) (v ▸ (norm_mul_le_inv_and_expSeries_bound o.1 (norm_sub_mul_le_one_of_ultrametric (pow_pos (one_pos.trans rw_p1) _) u1 (by simpa using a1 u))).1)]
theorem identityComponentFunctions_lim (H : ∀ n, ∀ ε > (0 : ℝ), ∃ F' ∈ identityComponentFunctions l, ∀ q : identityComponentPoints l, isLevelPointIdentityComponent n l q.1.1 q.1.2 → ‖F' q - F q‖ ≤ ε) : F ∈ identityComponentFunctions l := fun n => by
  classical
  have p1 := rw_p1 (p := p)
  obtain ⟨E, e1, e2⟩ := exists_indicator_isLevelPointIdentityComponent hl (n + 1)
  choose G g1 g2 using fun k : ℕ => H (n + 1) _ (Nat.one_div_pos_of_nat (n := k))
  choose G' g3 g4 using fun k => g1 k (n + 1)
  obtain ⟨I, _, a, g, b, e⟩ := levelPoint_uniform_limit_series_expansion hl (φ := fun z ψ => if o : isLevelPointIdentityComponent (n + 1) l z ψ then F ⟨(z, ψ), _, o⟩ else 0) (fun k => levelCharacterFunctionRing_mem.1 (mul_mem e1 (g3 k)))
    (fun _ _ => Nat.one_div_le_one_div) tendsto_one_div_add_atTop_nhds_zero_nat fun k z ψ o => by
      split_ifs with w
      · simpa only [Pi.mul_apply, (e2 z ψ o).1 w, one_mul, g4 k ⟨(z, ψ), _, w⟩ w] using g2 k ⟨(z, ψ), _, w⟩ w
      · simp only [Pi.mul_apply, (e2 z ψ o).2 w, zero_mul, sub_self, norm_zero]; positivity
  have lt : (p : ℝ) ^ n < p ^ (n + 1) := pow_lt_pow_right₀ p1 n.lt_succ_self
  refine ⟨fun z ψ => ∑ k, ψ.1 (a k) * sv (g k) z, levelCharacterFunctionRing_mem.2 ⟨I, _, a, g, fun k => overconvergent_of_bound (b k).choose_spec lt, fun _ _ _ => rfl⟩, fun q o => ?_⟩
  have o' := isLevelPointIdentityComponent_le o n.le_succ
  exact (dif_pos o').symm.trans (e _ _ (Ow_of_isLevelPointIdentityComponent hl o') (o.1.trans_lt lt))
end ProPGrothendieck.HyperbolicCurves
