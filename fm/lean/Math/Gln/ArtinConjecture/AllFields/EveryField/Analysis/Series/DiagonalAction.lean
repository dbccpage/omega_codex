import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Series
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {g : Fn K N} {z : Kˣ}

variable (s 𝒱) in
def generatorFunction (u : Emb p K → 𝒱.d) : Fn K N := fun ω => gen s 𝒱 u 0 ω.w ω.y

variable (K s 𝒱) in
def rows : Submodule (NormalClosureIntegers K)[X] (Fn K N) := .span _ (.range (generatorFunction s 𝒱))

theorem rows_le : rows K s 𝒱 ≤ polys s 𝒱 S := Submodule.span_mono <| Set.range_subset_iff.2 fun u => ⟨0, u, 0, fun _ _ => rfl, fun _ => by rw [pow_zero, div_one]; rfl⟩

variable (s 𝒱) in
theorem exists_low (u) : ∃ g ∈ rows K s 𝒱, ∀ ω : AffinoidPoint K N, g ω = gen s 𝒱 u 0 ω.w (clear .univ ω.y) := by
  refine ⟨∑ v : Emb p K → 𝒱.d, ((∏ σ, proj 𝒱 (u σ) (v σ) : ℤ) : (NormalClosureIntegers K)[X]) • generatorFunction s 𝒱 v,
    Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩), fun ω => ?_⟩
  simp only [fn_sum, fn_smul, map_intCast]
  simp only [Int.cast_prod, generatorFunction]
  rw [expand fun σ v => (proj 𝒱 (u σ) v : ℂ_[p]), gen_zero_eq_weightPow_mul]
  simp only [clear, Finset.mem_univ, if_true, clr_apply_zero_row, tv, hv_clr_eq_proj_mulVec 𝒱 (y_spec ω _).1]
  rfl

def IsDiagonalScaling (τ : Emb p K → ℂ_[p]) (ω ω' : AffinoidPoint K N) : Prop := ω'.w = ω.w ∧ ∀ σ, ω'.y σ = sc (τ σ) * ω.y σ

theorem isDiagonalScaling_mul_stepDiagonal (hz : ‖(z : K)‖ ≤ 1) (ω : AffinoidPoint K N) : IsDiagonalScaling (fun σ => embIn ℂ_[p] σ z) ω (ω.mul (dg N 1 z)) := by
  refine ⟨ω.mul_w _, fun σ => ?_⟩
  rw [ω.mul_y (stepDiagonal_mem_monoid hz), Pi.mul_apply, mats, IwAux.stepDiagonal_val, Matrix.diagonal_map (embIn ℂ_[p] σ).map_zero]
  simp only [sc, apply_ite (embIn ℂ_[p] σ), map_one, Nat.lt_one_iff, Fin.val_eq_zero_iff]

theorem exists_sc {z : K} (hz : ‖z‖ ≤ 1) {t : ℂ_[p]} (ht : ‖t‖ ≤ 1) (ω : AffinoidPoint K N) : ∃ ω', IsDiagonalScaling (fun σ => t * embIn ℂ_[p] σ z) ω ω' := by
  refine ⟨⟨ω.w, fun σ => sc (t * embIn ℂ_[p] σ z) * ω.y σ, ω.le, ω.mem.imp fun a h => ⟨h.1, fun σ i j => ?_, fun i => ?_⟩⟩, rfl, fun _ => rfl⟩
  · rw [sc, Matrix.diagonal_mul]
    exact WeightCharacter.mul_le (by split_ifs; exacts [norm_one.le, nmul ht ((norm_embedding₂ σ z).trans_le hz)]) (h.2.1 σ i j)
  · simp only [sc, Matrix.diagonal_mul]
    have := h.2.2 i
    split_ifs at this ⊢
    · simpa only [one_mul] using this
    · simpa only [Pi.mul_apply, sub_zero, mul_assoc, mul_div_assoc] using WeightCharacter.small_smul ht (WeightCharacter.small_mul hz this)

variable [HasQuad K] (hp : 2 < p)
include hp

theorem rows_norm (h : g ∈ rows K s 𝒱) (ω) : ‖g ω‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  rw [fn_sum]
  exact norm_sum_le_of_forall_le₇ zero_le_one fun u _ => nmul (norm_aeval (c u) ω.le) (gen_le hp u 0 ω)

theorem ofRow_eq (r) (ω : AffinoidPoint K N) : Crit.ofRow s 𝒱 r ω = ∑ u, algebraMap _ ℂ_[p] (r u) * gen s 𝒱 u 0 ω.w ω.y := by
  simp only [Crit.ofRow, crit_sum, Crit.smul_apply, Polynomial.aeval_C, Crit.of_gen hp _ (m := (0 : Emb p K → Fin N → ℕ)) fun _ _ => rfl]

variable (K s 𝒱)

theorem series_sc : ∃ k : ℕ, ∀ S, ∀ g ∈ polys (K := K) s 𝒱 S, (∀ ω, ‖g ω‖ ≤ 1) →
    ∃ (t : Finset (SeriesCoordinateIndex N (.univ : Finset (Emb p K)) →₀ ℕ)) (a : _ → Fn K N), 0 ∈ t ∧ (∀ m, a m ∈ rows K s 𝒱) ∧ ∀ τ ω ω', IsDiagonalScaling τ ω ω' →
    g ω' = ∑ m ∈ t, (∏ σ, τ σ) ^ (∑ i with i ≠ 0, 𝒱.hw i) / (p : ℂ_[p]) ^ k * (∏ i, (τ i.1.1 * rat .univ ω.y i / (p : ℂ_[p]) ^ k) ^ m i) * a m ω := by
  refine (series K s 𝒱 hp).imp fun k H S g hg b => ?_
  obtain ⟨Q, e⟩ := H .univ g (Submodule.span_mono (by rintro f ⟨k, u, m, -, h⟩; exact ⟨k, u, m, by simp, h⟩) hg) b
  choose L mem hL using exists_low (K := K) s 𝒱
  obtain ⟨t, ht⟩ := Finite.exists_le fun u => (Q u).support
  refine ⟨insert 0 t, fun m => ∑ u, (Q u).coeff m • L u, Finset.mem_insert_self _ _, fun m => Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (mem u),
    fun τ ω ω' h => mul_left_cancel₀ (prime_pow_ne_zero₅ k) ?_⟩
  have r (i) : rat .univ ω'.y i = τ i.1.1 * rat .univ ω.y i := by simp [rat, h.2, sc, i.2.2, mul_div_assoc]
  have l (u) : gen s 𝒱 u 0 ω'.w (clear .univ ω'.y) = (∏ σ, τ σ) ^ (∑ i with i ≠ 0, 𝒱.hw i) * L u ω := by
    simp only [hL, gen_zero_eq_weightPow_mul, clear, Finset.mem_univ, if_true, clr_apply_zero_row, tv, h.1, h.2, hv_clr_sc_mul_eq_pow_smul 𝒱 (y_spec ω _).1, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow]
    simp only [sc, Matrix.diagonal_mul, if_true, one_mul]
    ring
  simp only [e, fn_sum, Finset.mul_sum, fn_smul, r, l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MvPolynomial.eval₂_eq', Finset.sum_subset (Finset.Subset.trans (ht u) (Finset.subset_insert 0 t))
    (fun m _ n => by rw [MvPolynomial.notMem_support_iff.1 n, RingHom.map_zero, zero_mul]), Finset.sum_mul, h.1]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [← mul_assoc, mul_div_cancel₀ _ (prime_pow_ne_zero₅ k), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

omit hp in
theorem exists_fg {A M α : Type} [CommRing A] [CommRing M] [Algebra A M] (R : Submodule A M) (fg : R.FG) (B : α → M) {T : Set α} (fin : T.Finite) :
    ∃ W : Submodule A M, W.FG ∧ ∀ m ∈ T, ∀ a ∈ R, B m * a ∈ W :=
  ⟨_, (Submodule.fg_span (fin.image B)).mul fg, fun m h _ => Submodule.mul_mem_mul (Submodule.subset_span ⟨m, h, rfl⟩)⟩

theorem near_fg (hz : ‖(z : K)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) : ∃ W : Submodule (NormalClosureIntegers K)[X] (Fn K N), W.FG ∧
    ∀ f : Crit K s 𝒱, ∃ g ∈ W, ∀ ω : AffinoidPoint K N, ‖f (ω.mul (dg N 1 z)) - g ω‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨k, H⟩ := series_sc K s 𝒱 hp
  generalize ∑ i with i ≠ 0, 𝒱.hw i = h at H
  obtain ⟨y, y1, hy⟩ : ∃ y : K, ‖y‖ ≤ 1 ∧ ∀ σ, embIn ℂ_[p] σ (z : K) = p * embIn ℂ_[p] σ y :=
    ⟨z / p, by rw [norm_div, C.Rec.LF.norm_p p K]; exact div_le_one_of_le₀ hz (by positivity), fun σ => by rw [map_div₀, map_natCast, mul_div_cancel₀ _ p0]⟩
  let d (m : SeriesCoordinateIndex N (.univ : Finset (Emb p K)) →₀ ℕ) : ℕ := Fintype.card (Emb p K) * h + ∑ i, m i
  have (m : SeriesCoordinateIndex N (.univ : Finset (Emb p K)) →₀ ℕ) : ∃ B : Fn K N, ∀ (x : ℂ_[p]) (ω : AffinoidPoint K N),
      (∏ σ, x * embIn ℂ_[p] σ y) ^ h / (p : ℂ_[p]) ^ k * ∏ i, (x * embIn ℂ_[p] i.1.1 y * rat .univ ω.y i / (p : ℂ_[p]) ^ k) ^ m i = x ^ d m * B ω := by
    refine ⟨fun ω => (∏ σ, embIn ℂ_[p] σ y) ^ h / (p : ℂ_[p]) ^ k * ∏ i, (embIn ℂ_[p] i.1.1 y * rat .univ ω.y i / (p : ℂ_[p]) ^ k) ^ m i, fun x ω => ?_⟩
    simp only [mul_assoc x, mul_div_assoc x, mul_pow x, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, d, Finset.card_univ]
    ring
  choose B hB using this
  have fin : {m | d m ≤ e}.Finite := (Finsupp.finite_of_degree_le e).subset fun m l => by
    simp only [Set.mem_setOf_eq, d, Finsupp.degree_eq_sum] at l ⊢; omega
  clear_value d
  obtain ⟨W, fg, hW⟩ := exists_fg (rows K s 𝒱) (Submodule.fg_span (Set.finite_range (generatorFunction (K := K) s 𝒱))) B fin
  refine ⟨W, fg, fun f => ?_⟩
  obtain ⟨g, hg, le, l⟩ := approx f (inv_prime_pow_pos₂ p e)
  obtain ⟨t, a, -, mem, eq⟩ := H _ g hg le
  replace eq (x ω ω') (h : IsDiagonalScaling (fun σ => x * embIn ℂ_[p] σ y) ω ω') : g ω' = ∑ m ∈ t, x ^ d m * (B m ω * a m ω) :=
    (eq _ _ _ h).trans (Finset.sum_congr rfl fun m _ => by rw [hB, mul_assoc])
  refine ⟨∑ m ∈ t with d m ≤ e, ((p ^ d m : ℕ) : (NormalClosureIntegers K)[X]) • (B m * a m), W.sum_mem fun m hm => W.smul_mem _
    (hW m (Finset.mem_filter.1 hm).2 _ (mem m)), fun ω => norm_sub_le_trans₂ (l _) ?_⟩
  rw [eq p ω _ (by simpa only [hy] using isDiagonalScaling_mul_stepDiagonal (z := z) (hz.trans (p1 (p := p)).le) ω), ← t.sum_filter_add_sum_filter_not (d · ≤ e)]
  simp only [fn_sum, fn_smul, map_natCast]
  simp only [Nat.cast_pow, show ∀ m, (B m * a m) ω = B m ω * a m ω from fun _ => rfl, add_sub_cancel_left]
  exact tail_le d (fun x hx => (exists_sc y1 hx.le ω).elim fun ω' h => by rw [← eq x ω ω' h]; exact le ω') e

theorem near_alg : ∃ C : ℝ, ∀ (z : Kˣ) (r : ℝ), ‖(z : K)‖ ≤ 1 → C * ‖(z : K)‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) ≤ r → r ≤ 1 →
    ∀ f : Crit K s 𝒱, ∃ φ : AffinoidPoint K N → ℂ_[p], (∀ S D, IsUniformLimitOn s 𝒱 S D φ) ∧ ∀ ω : AffinoidPoint K N, ‖f (ω.mul (dg N 1 z)) - φ ω‖ ≤ r := by
  obtain ⟨k, H⟩ := series_sc K s 𝒱 hp
  generalize ∑ i with i ≠ 0, 𝒱.hw i = h at H ⊢
  obtain ⟨P, P1, hP⟩ : ∃ P : ℝ, 1 ≤ P ∧ ∀ a : ℂ_[p], ‖a / (p : ℂ_[p]) ^ k‖ = P * ‖a‖ :=
    ⟨_, (one_le_inv₀ (inv_prime_pow_pos₂ p k)).2 (inv_prime_pow_le_one₂ p k), fun a => by rw [norm_div, norm_prime_pow_padicComplex₂, inv_mul_eq_div]⟩
  generalize hE : Module.finrank ℚ_[p] K * h = E
  refine ⟨P * P ^ (E + 1), fun z r hz hr r1 f => ?_⟩
  rw [mul_assoc, ← mul_pow] at hr
  have z0 : 0 < ‖(z : K)‖ := norm_pos_iff.2 z.ne_zero
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have z1 : P * ‖(z : K)‖ ≤ 1 := (pow_le_one_iff_of_nonneg (by positivity) E.succ_ne_zero).1 ((le_mul_of_one_le_left (by positivity) P1).trans (hr.trans r1))
  obtain ⟨g, hg, le, l⟩ := approx f r0
  obtain ⟨t, a, t0, mem, eq⟩ := H _ g hg le
  refine ⟨fun ω => (∏ σ, embIn ℂ_[p] σ (z : K)) ^ h / (p : ℂ_[p]) ^ k * a 0 ω, fun S D =>
    const_mem (div_mem (pow_mem (prod_mem fun σ _ => emb_mem σ (z : K)) h) (pow_mem (natCast_mem _ p) k)) _ (IsUniformLimitOn.of (rows_le (mem 0))), fun ω => norm_sub_le_trans₂ (l _) ?_⟩
  rw [eq _ _ _ (isDiagonalScaling_mul_stepDiagonal hz ω), ← Finset.add_sum_erase _ _ t0]
  simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine norm_sum_le_of_forall_le₇ r0.le fun m hm => nmul (le_trans ?_ hr) (rows_norm hp (mem m) ω)
  rw [pow_succ, ← mul_assoc]
  refine norm_mul_le_of_le ?_ ?_
  · simp only [hP, norm_pow, norm_prod, norm_embedding₂, Finset.prod_const, Finset.card_univ, AlgHom.card, ← pow_mul, hE]
    gcongr
    exact le_mul_of_one_le_left z0.le P1
  · refine le_trans ?_ (pow_le_of_le_one (n := ∑ i, m i) (by positivity) z1 fun c =>
      Finset.ne_of_mem_erase hm (Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 c i (Finset.mem_univ _)))
    simp only [norm_prod, norm_pow, hP, ← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    exact nmul (norm_embedding₂ _ _).le (cc_le i.1.1 i.1.2 ω)

theorem fil_row : ∃ k : ℕ, ∀ f ∈ Crit.fil (K := K) s 𝒱 ∅, ∃ r, ∀ ω : AffinoidPoint K N, ω.w = 0 → (p : ℂ_[p]) ^ k * f ω = Crit.ofRow s 𝒱 r ω := by
  refine (series K s 𝒱 hp).imp fun k H f hf => ?_
  choose g hg le l using fun n => fil_approx hp hf (inv_prime_pow_pos₂ p n)
  have c : Continuous fun r (ω : {ω : AffinoidPoint K N // ω.w = 0}) => Crit.ofRow s 𝒱 r ω.1 := by
    simp only [ofRow_eq hp]
    have : Continuous (algebraMap (NormalClosureIntegers K) ℂ_[p]) := (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp continuous_subtype_val
    exact continuous_pi fun ω => continuous_finset_sum _ fun u _ => (this.comp (continuous_apply u)).mul continuous_const
  have t : Tendsto (fun n (ω : {ω : AffinoidPoint K N // ω.w = 0}) => (p : ℂ_[p]) ^ k * g n ω.1) atTop (𝓝 fun ω => (p : ℂ_[p]) ^ k * f ω.1) := tendsto_pi_nhds.2 fun ω =>
    (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => norm_sub_le_symm (l n ω.1 ω.2)) (tendsto_inv_prime_pow_zero p))).const_mul _
  refine ((isCompact_range c).isClosed.mem_of_tendsto t (.of_forall fun n => ?_)).imp fun r e ω h => (congrFun e ⟨ω, h⟩).symm
  obtain ⟨Q, e⟩ := H _ _ (hg n) (le n)
  have : IsEmpty (SeriesCoordinateIndex N (∅ : Finset (Emb p K))) := ⟨fun i => Finset.notMem_empty _ i.2.1⟩
  choose q hq using fun u => MvPolynomial.C_surjective _ (Q u)
  refine ⟨fun u => (q u).coeff 0, funext fun ω => ?_⟩
  have cl : clear ∅ ω.1.y = ω.1.y := funext fun σ => if_neg (Finset.notMem_empty σ)
  simp only [e, ofRow_eq hp, ← hq, MvPolynomial.eval₂_C, cl, ω.2, Polynomial.coeff_zero_eq_aeval_zero']
  rfl
end ArtinAllFields.EF.An.RatioSeries
