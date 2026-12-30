import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.CharacterCover
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄.ArtinHasse₂
open Filter Topology Finset
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {κ : Type} [Fintype κ] {G : Cover p K κ} {w : AddChar G.X ℂ_[p]} {c : Emb p K → ℂ_[p]} {t u v : ℂ_[p]} {y : TiltCp p}

theorem rigid (h : G.IsMult w c) : Rigid G := by
  intro ι X _ D φ hφ hq
  obtain ⟨b, hb⟩ := MultiplicativeGroup.pre h
  obtain ⟨o, ho⟩ := co_surj D (u := 0) (by simp)
  have φo : φ o = 0 := co_inj ((mor_origin hφ ho).trans (co_zero G).symm)
  have m := Disc.IsMor.mono hφ le_top
  funext x
  refine (h.bij 1 continuous_const).unique (fun a => ?_) (by simp)
  have : (⟨_, m.comp_mem (Disc.mem_hol (hb.tail_mem 0 a))⟩ : D.hol) * (⟨_, m.comp_mem (Disc.mem_hol (hb.mem a))⟩ - 1) = 0 :=
    Subtype.ext (funext fun x => (MultiplicativeGroup.padicLog_eq_tail_mul (hb.lt _)).symm.trans (by simp [h.log, G.q_smul, hq]))
  obtain e | e := mul_eq_zero.1 this
  · simpa [φo, MultiplicativeGroup.tail_succ (p := p) (t := 0) (by simp) 0, MultiplicativeGroup.lc] using congrFun (congrArg Subtype.val e) o
  · exact congrFun (congrArg Subtype.val (sub_eq_zero.1 e)) x

theorem hasSum_log (h : ‖t‖ < 1) : HasSum (fun n : ℕ => t ^ n / n) (-P.padicLogarithm (1 - t)) := by
  have s : Summable fun n => (MultiplicativeGroup.lc (n + 0) : ℂ_[p]) * (-t) ^ n :=
    .of_norm_bounded (MultiplicativeGroup.summable_bound (norm_nonneg _) h _) fun n => norm_mul_le_of_le (MultiplicativeGroup.norm_lc 0 n) (by simp)
  rw [MultiplicativeGroup.padicLog_eq_tail_mul (by simpa), sub_sub_cancel_left, mul_neg, neg_neg, ← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, div_zero, sub_zero]
  refine (s.hasSum.mul_right t).congr_fun fun n => ?_
  simp [MultiplicativeGroup.lc, div_mul_eq_mul_div, ← mul_pow, pow_succ]

theorem padicLog_pow_of_norm_sub_one_lt (h : ‖u - 1‖ < 1) (n : ℕ) : ‖u ^ n - 1‖ < 1 ∧ P.padicLogarithm (u ^ n) = n * P.padicLogarithm u := by
  have l (n : ℕ) : ‖u ^ n - 1‖ < 1 := by simpa using (norm_pow_sub_pow_le₂ (nle h.le norm_one.le) norm_one.le n).trans_lt h
  refine ⟨l n, ?_⟩
  induction n with
  | zero => rw [MultiplicativeGroup.padicLog_eq_tail_mul (l 0)]; simp
  | succ n ih => rw [pow_succ, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (l n) h, ih]; push_cast; ring

theorem norm_padicLog_sub_eq_norm_sub (hv : ‖v - 1‖ < 1) (h : ‖u - v‖ ≤ 1 / 3) : ‖P.padicLogarithm u - P.padicLogarithm v‖ = ‖u - v‖ := by
  have v1 : ‖v‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add hv
  obtain ⟨z, rfl⟩ : v ∣ u := (Ne.isUnit (norm_pos_iff.1 (v1 ▸ one_pos))).dvd
  rw [← mul_sub_one, norm_mul, v1, one_mul] at h ⊢
  rw [MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt hv (by linarith), add_sub_cancel_left, MultiplicativeGroup.norm_padicLog_eq h]

theorem norm_padicLog_sub_le_one (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) (h : ‖u - v‖ ≤ ‖(p : ℂ_[p])‖) : ‖P.padicLogarithm u - P.padicLogarithm v‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (x := 1 / 3) (by norm_num) (mixed p).lt
  have := MultiplicativeGroup.pow_near (nle hu.le norm_one.le) (nle hv.le norm_one.le) h N
  rwa [← norm_padicLog_sub_eq_norm_sub (padicLog_pow_of_norm_sub_one_lt hv _).1 (this.trans hN.le), (padicLog_pow_of_norm_sub_one_lt hu _).2, (padicLog_pow_of_norm_sub_one_lt hv _).2, ← mul_sub, norm_mul, Nat.cast_pow, norm_pow,
    mul_le_iff_le_one_right (pow_pos (mixed p).pos N)] at this

variable (p) in
def mu (m : ℕ) : ℤ := if ¬ p ∣ m then ArithmeticFunction.moebius m else 0

theorem sum_mu (e : ℕ) {k : ℕ} (h : ¬ p ∣ k) : ∑ m ∈ (p ^ e * k).divisors, mu p m = if k = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.one_apply, ← ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.coe_mul_zeta_apply]
  simp only [mu, ← sum_filter]
  congr 1; ext m
  simp only [mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨(hp.1.coprime_pow_of_not_dvd c).dvd_of_dvd_mul_left a, right_ne_zero_of_mul b⟩,
    fun ⟨a, b⟩ => ⟨⟨a.mul_left _, mul_ne_zero (pow_ne_zero _ hp.1.ne_zero) b⟩, fun c => h (c.trans a)⟩⟩

variable (p) in
theorem norm_mu (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] (m : ℕ) : ‖(mu p m / m : L)‖ ≤ 1 := by
  by_cases h : p ∣ m
  · simp [mu, h]
  rw [show (mu p m / m : L) = algebraMap ℚ_[p] L (mu p m / m) by simp, norm_algebraMap', norm_div,
    Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 h), div_one]
  exact Padic.norm_int_le_one _

theorem artinHasse (h : ‖t‖ < 1) : ∃ s, HasSum (fun m : ℕ => mu p m / m * -P.padicLogarithm (1 - t ^ m)) s ∧ HasSum (fun k : ℕ => t ^ p ^ k / p ^ k) s := by
  let F (a : ℕ × ℕ) : ℂ_[p] := mu p a.1 * (t ^ (a.1 * a.2) / (a.1 * a.2 : ℕ))
  have S : Summable F := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| NormedAddCommGroup.tendsto_nhds_zero.2 fun ε hε => by
    refine ((eventually_cofinite.1 (NormedAddCommGroup.tendsto_nhds_zero.1 (hasSum_log h).summable.tendsto_cofinite_zero ε hε)).biUnion
      fun k _ => k.divisorsAntidiagonal.finite_toSet).subset fun a ha => Set.mem_biUnion (x := a.1 * a.2) ?_ ?_
    · exact fun k => ha ((nmul (IsUltrametricDist.norm_intCast_le_one _ _) le_rfl).trans_lt k)
    · exact Nat.mem_divisorsAntidiagonal.2 ⟨rfl, fun k => ha (by simp only [Set.mem_setOf, F, k]; simpa)⟩
  refine ⟨_, S.hasSum.prod_fiberwise fun m => ?_, ?_⟩
  · obtain rfl | m0 := eq_or_ne m 0
    · simp [F]
    refine ((hasSum_log (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h m0)).mul_left _).congr_fun fun n => ?_
    simp only [F]; push_cast; ring
  have : HasSum (fun k : ℕ => (∑ m ∈ k.divisors, mu p m : ℤ) * (t ^ k / k)) (∑' a, F a) := by
    refine (S.hasSum.tsum_fiberwise fun a => a.1 * a.2).congr_fun fun k => ?_
    rw [_root_.tsum_subtype, tsum_eq_sum (s := k.divisorsAntidiagonal), ← Nat.sum_divisorsAntidiagonal fun m _ => mu p m, Int.cast_sum, sum_mul]
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨rfl, -⟩ := Nat.mem_divisorsAntidiagonal.1 ha
      rw [Set.indicator_of_mem (by exact rfl)]
    · refine fun a ha => Set.indicator_apply_eq_zero.2 fun (e : a.1 * a.2 = k) => ?_
      obtain rfl : k = 0 := by simpa [e] using ha
      simp only [F, e]; simp
  refine (((Nat.pow_right_injective hp.1.two_le).hasSum_iff fun k hk => ?_).2 this).congr_fun fun e => ?_
  · obtain rfl | k0 := eq_or_ne k 0
    · simp
    obtain ⟨e, k, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd k0 p hp.1.ne_one
    rw [sum_mu e hd, if_neg fun h => hk ⟨e, by simp [h]⟩]; simp
  · have := sum_mu e hp.1.not_dvd_one
    rw [mul_one] at this
    simp only [Function.comp, this]; simp

def Λ (y : TiltCp p) : ℂ_[p] := ∑' l : ℤ, (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p l y)

theorem hasSum_Λ (hy : ‖y‖ < 1) : HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p l y)) (Λ y) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_zero_iff_norm_tendsto_zero.2 ?_)).hasSum
  simpa only [norm_mul, norm_zpow, norm_sharp, norm_frobeniusIterate, one_mul] using null (mixed p).pos (mixed p).lt (norm_nonneg _) hy one_pos (pR (p := p))

def IsLog (y : TiltCp p) (z : ℂ_[p]) : Prop := ∀ N : ℕ, ‖z - p ^ N * -P.padicLogarithm (1 - sharp (frobeniusZPow p (-N) y))‖ ≤ ‖(p : ℂ_[p])‖ ^ N

theorem eq_Λ (hy : ‖y‖ < 1) {z : ℕ → ℂ_[p]} (hz : ∀ m, IsLog (y ^ (m + 1)) (z m))
    (h : HasSum (fun m : ℕ => mu p (m + 1) / (m + 1 : ℕ) * z m) u) : u = Λ y := by
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (MultiplicativeGroup.tendsto_p (p := p)) fun N => ?_)
  obtain ⟨s, h1, h2⟩ := artinHasse (sharp_lt hy (-N))
  rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, div_zero, zero_mul, sub_zero] at h1
  refine norm_sub_le_trans_ultrametric₂ (Ser.hasSum_norm_le (h.sub (h1.mul_left ((p : ℂ_[p]) ^ N))) (by positivity) fun m => ?_) ?_
  · rw [mul_left_comm, ← mul_sub, ← map_pow, ← map_pow]
    exact nmul (norm_mu p _ _) (hz m N)
  rw [norm_sub_rev]
  have p0 := LF.p_ne p ℂ_[p]
  refine Ser.hasSum_norm_le (((Equiv.subRight (N : ℤ)).hasSum_iff.2 (hasSum_Λ hy)).nat_add_neg_add_one.sub (h2.mul_left _)) (by positivity) fun k => ?_
  refine le_of_eq_of_le (congrArg norm ?_) (nmul (nmul (sharp_lt hy (-(k + 1) - N)).le (npow (mixed p).lt.le (k + 1))) (norm_pow (p : ℂ_[p]) N).le)
  simp only [Function.comp, Equiv.subRight_apply, ← map_pow sharp, frobenius_pow_prime_pow, ← sub_eq_add_neg, neg_sub, sub_neg_eq_add, zpow_sub₀ p0, zpow_add₀ p0,
    zpow_natCast, zpow_one]
  ring

theorem isLog_co {b : Module.Basis κ ℚ_[p] K} (h : MultiplicativeGroup.Pre G.D w b) (x : G.X) (i : κ) : IsLog (-co G.D x i) (-P.padicLogarithm (w (b i • x))) := fun N => by
  have e := MultiplicativeGroup.char_pow (MultiplicativeGroup.ch K w x) (b i / p ^ N) N
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (LF.p_ne p K)), MultiplicativeGroup.character_apply_eq_smul, MultiplicativeGroup.character_apply_eq_smul] at e
  have k := (CongruentModP.zero.sub ⟨norm_frobenius_le_one (co_lt G.D x i).le _, T_eq (D := G.D) x i (-N) ▸ (h.tilts x i).near N⟩).2
  rw [← e, (padicLog_pow_of_norm_sub_one_lt (h.lt _) _).2, Nat.cast_pow, mul_neg, neg_sub_neg, ← mul_sub]
  refine nmul' (norm_pow _ _).le (norm_padicLog_sub_le_one (by simpa using norm_frobenius_lt_one (co_lt G.D x i) (-N)) (h.lt _) ?_)
  rw [norm_sub_rev]
  exact le_of_eq_of_le (congrArg norm (by simp; ring)) k

theorem exists_dual (b : Module.Basis κ ℚ_[p] K) (i₀ : κ) : ∃ a : K, a ≠ 0 ∧ ∀ z : Emb p K → ℂ_[p],
    (∀ i ≠ i₀, ∑ σ : Emb p K, z σ * σ (b i) = 0) → ∀ τ, z τ = τ a * ∑ σ : Emb p K, z σ * σ (b i₀) := by
  classical
  refine ⟨b.traceDual i₀, b.traceDual.ne_zero _, fun z h τ => ?_⟩
  generalize hs : ∑ σ : Emb p K, z σ * σ (b i₀) = s
  refine (linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]).eq_coords_of_eq (g := fun τ : Emb p K => τ (b.traceDual i₀) * s) (b.ext fun i => ?_) τ
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, mul_right_comm _ s, ← map_mul, ← sum_mul]
  rw [← trace_eq_sum_embeddings, b.trace_traceDual_mul]
  by_cases e : i = i₀ <;> simp [e, h, hs]

theorem hasCurve (h : G.IsMult w c) : HasCurve G fun τ y => (c τ)⁻¹ * Λ y := by
  classical
  obtain ⟨b, hb⟩ := MultiplicativeGroup.pre h
  obtain ⟨i₀⟩ := b.index_nonempty
  obtain ⟨a, a0, ha⟩ := exists_dual b i₀
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 hb.small
  obtain ⟨e, e0, he⟩ : ∃ e : K, e ≠ 0 ∧ ‖e‖ < r := let ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 (LF.norm_p_lt p K)
    ⟨p ^ n, pow_ne_zero _ (LF.p_ne p K), by rwa [norm_pow]⟩
  have hol (m : ℕ) : Hol K (std p Unit) fun x => co (std p Unit) x () ^ m := by
    induction m with
    | zero => simpa using Hol.const (one_mem _)
    | succ m ih => simpa only [pow_succ] using ih.mul (.coord ())
  choose φ hφ hc using fun m : ℕ => exists_mor (K := K) (D := std p Unit) G.D (t := fun i x => if i = i₀ then -co (std p Unit) x () ^ (m + 1) else 0)
    (fun i => by
      split_ifs
      · simpa using (Hol.const (zero_mem _)).sub (hol (m + 1))
      · exact .const (zero_mem _))
    fun i x => by
      split_ifs
      · rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (co_lt _ _ _) m.succ_ne_zero
      · simp
  have lg x i : ∑ σ : Emb p K, c σ * G.q σ x * σ (b i) = P.padicLogarithm (w (b i • x)) := by
    rw [h.log]; exact sum_congr rfl fun σ _ => by rw [G.q_smul]; ring
  have hq m x τ : c τ * G.q τ (φ m x) = τ a * P.padicLogarithm (w (b i₀ • φ m x)) := by
    rw [← lg]
    refine ha (fun σ => c σ * G.q σ (φ m x)) (fun i hi => ?_) τ
    rw [lg]
    refine norm_le_zero_iff.1 (ge_of_tendsto' (MultiplicativeGroup.tendsto_p (p := p)) fun N => ?_)
    simpa [hc, hi, MultiplicativeGroup.padicLog_eq_tail_mul (p := p) (u := 1) (by simp)] using isLog_co hb (φ m x) i N
  obtain ⟨f, hf, hs⟩ := exists_hasSum (D := std p Unit) (G := G) (.refl ℕ) (φ := fun m : ℕ => (mu p (m + 1) / (m + 1 : ℕ) * e) • φ m)
    (fun m => Submodule.smul_mem _ _ (hφ m)) fun ρ hρ ε hε => by
      obtain ⟨s, s0, s1, hs⟩ := Ser.exists_rho hρ
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one s0.le s1)).eventually_le_const hε] with m hm x hx
      refine (hr (by rw [dist_zero_right, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mu p K _)).trans_lt he) _).trans ?_
      rw [rad_eq, hc, pi_norm_le_iff_of_nonneg hε.le]
      intro i
      split_ifs
      · rw [norm_neg, norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) ((co_le _ _).trans (hx.trans hs)) _).trans hm
      · simp [hε.le]
  refine (hf.smul (-(e * a)⁻¹)).congr fun τ x => (eq_inv_mul_iff_mul_eq₀ (h.c_ne τ)).2 ?_
  refine eq_Λ (co_lt _ _ _) (z := fun m => -P.padicLogarithm (w (b i₀ • φ m x))) (fun m => by simpa [hc] using isLog_co hb (φ m x) i₀)
    ((((hs τ x).mul_left _).mul_left _).congr_fun fun m => ?_)
  have := (map_ne_zero τ).2 e0
  rw [← (inv_mul_eq_iff_eq_mul₀ ((map_ne_zero τ).2 a0)).2 (hq m x τ)]
  simp only [Pi.smul_apply, G.q_smul, map_mul, map_neg, map_inv₀, map_div₀, map_natCast, map_intCast]
  field_simp

theorem exists_primitive (U : Unif p K) {n : ℕ} (hn : p ^ U.f = n + 1) [NeZero n] : ∃ t : K, IsPrimitiveRoot t n := by
  refine card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.1 ((card_rootsOfUnity _ _).antisymm ?_)
  have := Nat.card_le_card_of_surjective (α := Option (rootsOfUnity n K)) (β := {t : K // t ^ p ^ U.f = t})
    (Option.rec ⟨0, by simp [hn]⟩ fun t => ⟨t.1, by rw [hn, pow_succ, (mem_rootsOfUnity' _ _).1 t.2, one_mul]⟩) fun ⟨t, h⟩ => by
      obtain rfl | h0 := eq_or_ne t 0
      · exact ⟨.none, rfl⟩
      · exact ⟨some (rootsOfUnity.mkOfPowEq t (by simpa [hn, pow_succ, h0] using h)), rfl⟩
  rw [LF.card_digits, hn, Finite.card_option] at this
  simpa using this

theorem project (U : Unif p K) {d : Emb p K → ℂ_[p]} (h : HasCurve G fun τ y => d τ * Λ y) :
    HasCurve G fun τ y => d τ / p ^ U.d τ * lam U (p ^ U.f) τ y := by
  have f0 := LF.f_pos U
  have Q1 : 1 < p ^ U.f := Nat.one_lt_pow f0.ne' hp.1.one_lt
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 Q1.pos
  have n0 : NeZero n := ⟨by omega⟩
  obtain ⟨t, ht⟩ := exists_primitive U hn
  obtain ⟨ω, hω, e⟩ := exists_omega U (t := t) (by rw [hn, pow_succ, ht.1, one_mul])
  have lt (j : ℕ) x : ‖ω ^ j * co (std p Unit) x ()‖ < 1 := (nmul (norm_le_one_of_mem_algClosurePrimeField (pow_mem hω j)) le_rfl).trans_lt (co_lt _ _ _)
  refine (Im.sum (range n) fun j => (h.im ((Hol.const (pow_mem hω j)).mul (.coord ())) (lt j)).smul (t ^ j * n)⁻¹).congr fun τ x => ?_
  replace lt j := lt j x
  generalize co (std p Unit) x () = y at lt
  have ht' := ht.map_of_injective (f := τ) τ.injective
  have t0 := ht'.ne_zero n0.1
  have p0 := LF.p_ne p ℂ_[p]
  have S : HasSum (fun l : ℤ => (∑ j ∈ range n, (sharp (frobeniusZPow p l ω) / τ t) ^ j) * (d τ / n * ((p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p l y))))
      (∑ j ∈ range n, τ (t ^ j * n)⁻¹ * (d τ * Λ (ω ^ j * y))) := by
    refine (hasSum_sum fun j _ => ((hasSum_Λ (lt j)).mul_left _).mul_left _).congr_fun fun l => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by simp only [map_mul, map_pow, map_inv₀, map_natCast]; ring
  have inj : Function.Injective fun i : ℤ => U.d τ + U.f * i := fun i j h => by simpa [f0.ne'] using h
  refine ((inj.hasSum_iff fun l hl => ?_).2 S).tsum_eq.symm.trans ?_
  · obtain ⟨r, i, hr, rfl⟩ : ∃ (r : ℕ) (i : ℤ), r < U.f ∧ l = r + (U.d τ + U.f * i) := by
      have f0 : (0 : ℤ) < U.f := by omega
      have := Int.emod_add_mul_ediv (l - U.d τ) U.f
      have := Int.emod_nonneg (l - U.d τ) f0.ne'
      have := Int.emod_lt_of_pos (l - U.d τ) f0
      exact ⟨((l - U.d τ) % U.f).toNat, (l - U.d τ) / U.f, by omega, by omega⟩
    have r1 : 1 < p ^ r := Nat.one_lt_pow (fun h => hl ⟨i, by simp [h]⟩) hp.1.one_lt
    have r2 := Nat.pow_lt_pow_right hp.1.one_lt hr
    rw [← frobenius_pow_prime_pow _ _ ω, map_pow, e, ← pow_sub_one_mul r1.pos.ne', mul_div_cancel_right₀ _ t0,
      geom_sum_eq (ht'.pow_ne_one_of_pos_of_lt (by omega) (by omega)), pow_right_comm, ht'.1]
    simp
  · simp only [lam, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have := n0.1
    simp only [Function.comp, e, div_self t0, one_pow, sum_const, card_range, nsmul_one, term, map_pow, map_natCast, zpow_neg, zpow_add₀ p0,
      zpow_mul, zpow_natCast]
    field_simp

end ArtinSoluble.C.Rec.Tower₄.ArtinHasse₂
