import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.Comparisons
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RealFunctions
import Gln.GaussianModel.FiniteCovers.Assembly.RealRepresentations

namespace FiniteCoverTheory.Generic
open GaussianFoundations Isolation Poles PrimeWeightArithmetic Real Filter Topology
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {R : Rep Z}

structure IsTamed (R : Rep Z) (Λ : Local Z) : Prop where
  isIntegral : R.IsIntegral Λ
  conj_le : ∃ C : ℝ, ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ ≤ exp (C * Z.pos z)
  notIsolated : R.NotIsolated Λ
  conj_eq : R.IsPure Λ → ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖

theorem IsTamed.isBounded {Λ} (h : IsTamed R Λ) : R.IsBounded Λ := h.conj_le.imp fun _ => Λ.eventually_good.mono

namespace PrimeWeightArithmetic.Cleared
variable {O : Set Nat.Primes} (h : Cleared S E O) (mem : ∀ z, z ∈ R.H) (tr : ∀ z, R.tr z = S.f z) {p : Nat.Primes} {z : Z} {α : ℂ}
include h tr

theorem isIntegral : R.IsIntegral S.Λ := isIntegral_of_den fun p good ε pos => (h.den_powers good pos).mono fun r k z c => by
  obtain ⟨d, a, b, i⟩ := k z c
  exact ⟨d, a, b, by simpa [tr] using i.algebraMap (B := ℂ)⟩

variable (good : p ∈ S.Λ.good) (w : S.Λ.IsPower p z) (m : α ∈ (R.Θ z).charpoly.roots)
include mem good w m

theorem lemma95 {σ : ℂ →+* ℂ} {C K : ℝ} (C0 : 0 ≤ C) (le : ∀ q ∈ O, ∀ g ∈ S.values q, ‖σ g‖ ≤ K * exp (C * log q)) : ‖σ α‖ ≤ exp (C * Z.pos z) := by
  have pos : 0 < Z.pos z := let ⟨r, r0, c⟩ := w; pos_of_isConj_pow c ▸ mul_pos (mod_cast r0) (log_prime_pos p)
  have lim : Tendsto (fun r : ℕ => z ^ r) atTop (far S p) := tendsto_inf.2 ⟨tendsto_comap_iff.2 <| by
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.atTop_mul_const pos, tendsto_principal.2 ((eventually_gt_atTop 0).mono fun _ => isPower_pow w)⟩
  have key {C} (le : ∀ᶠ z in far S p, ‖σ (S.f z)‖ ≤ exp (C * Z.pos z)) : ‖σ α‖ ≤ exp (C * Z.pos z) := by
    have big : (fun r : ℕ => σ (R.tr (z ^ r))) =O[atTop] (exp (C * Z.pos z) ^ ·) := .of_norm_eventuallyLE <| (lim.eventually le).mono fun r l => by
      simpa [tr, ← exp_nat_mul, mul_left_comm] using l
    obtain ⟨K, -, k⟩ := Asymptotics.bound_of_isBigO_nat_atTop big
    refine SlidingFunctions.Traces.norm_le_of_sums (s := (R.Θ z).charpoly.roots.map σ) (exp_pos _) ⟨K, fun r => ?_⟩ (Multiset.mem_map_of_mem _ m)
    simpa [tr_pow (mem z), map_multiset_sum] using k (x := r) (by positivity)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ (eventually_nhdsWithin_of_forall fun ε pos => key (h.growth_powers C0 le good (ε := ε) pos))
  exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds

theorem theorem2 (pure : R.IsPure S.Λ) (σ : ℂ →+* ℂ) : ‖σ α‖ = ‖α‖ := by
  have norm {z α} (m : α ∈ (R.Θ z).charpoly.roots) : ‖α‖ = exp (R.a / 2 * Z.pos z) := by rw [Join.norm_root R (mem z) m, Join.size, mul_div_right_comm]
  have le (σ : ℂ →+* ℂ) : ‖σ α‖ ≤ ‖α‖ := by
    obtain ⟨K, dK, small⟩ := (((eventually_cofinite.1 pure).biUnion fun q _ => (S.values q).finite_toSet).image fun g : ℝ => ‖σ g‖).bddAbove.exists_ge R.d
    refine norm m ▸ h.lemma95 mem tr good w m (K := K) (by positivity) fun q _ g v => by_contra fun no => no ?_
    refine (small _ ⟨g, Set.mem_biUnion (x := q) (fun pure => no ?_) v, rfl⟩).trans (le_mul_of_one_le_right (R.d.cast_nonneg.trans dK) (one_le_exp (by positivity)))
    obtain ⟨good, y, c, rfl⟩ := S.mem_values.1 v
    have w := Local.isPower_of_isConj c
    rw [← tr, Rep.tr, Matrix.trace_eq_sum_roots_charpoly, map_multiset_sum, ← pos_of_isConj c]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (R.a / 2 * Z.pos y)) ?_).trans ?_)
    · simp only [Multiset.forall_mem_map_iff]
      refine fun β m => ((pure y w β m _ (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (h.isIntegral tr q good y w β m).tower_top, ?_⟩)).trans (norm m)).le
      exact minpoly.aeval_algHom ℚ σ.toRatAlgHom β
    · rw [nsmul_eq_mul]; gcongr; exact le_trans (by simpa using (R.Θ y).charpoly.card_roots') dK
  obtain ⟨r, -, c⟩ := id w
  have e : ‖α‖ ^ 2 = (p ^ (R.a * r) : ℕ) := by
    rw [norm m, pos_of_isConj_pow c, ← exp_nat_mul, Nat.cast_pow, ← rpow_natCast, rpow_def_of_pos (mod_cast p.2.pos)]; push_cast; ring_nf
  have prod : ‖σ α‖ * ‖σ.comp (starRingEnd ℂ) α‖ = ‖α‖ ^ 2 := by
    rw [← norm_mul, σ.comp_apply, ← map_mul, Complex.mul_conj', ← Complex.ofReal_pow, e, Complex.ofReal_natCast, map_natCast, Complex.norm_natCast]
  have pos : 0 < ‖α‖ := norm m ▸ exp_pos _
  exact (le σ).antisymm (by nlinarith [mul_le_mul_of_nonneg_left (le (σ.comp (starRingEnd ℂ))) (norm_nonneg (σ α))])

end PrimeWeightArithmetic.Cleared

theorem PrimeWeightArithmetic.Cleared.isTamed {O} (h : Cleared S E O) (real : R.IsReal) (f : ∀ z, S.f z = (R.tr z).re) : IsTamed R S.Λ := by
  obtain ⟨O, h, C, C0, le⟩ := h.growth
  have tr (z) : R.tr z = S.f z := Complex.ext (f z).symm (real.im z)
  refine ⟨h.isIntegral tr, ⟨C, fun p good z w α m α' m' => ?_⟩, fun σ => ?_, fun pure p good z w α m α' m' => ?_⟩
  · obtain ⟨σ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root m'
    obtain ⟨K, -, le⟩ := le σ
    exact h.lemma95 real.mem tr good w m C0 le
  · simp only [tr]
    refine h.notIsolated (fun x y c => ?_) σ
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    rw [f, f, tr_conj (real.mem g)]
  · obtain ⟨σ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root m'
    exact h.theorem2 real.mem tr good w m pure σ

theorem isTamed (real : R.IsReal) (f : ∀ z, S.f z = (R.tr z).re) (field : S.Over E) (descends : Descends S E) (twisted : Twisted S) : IsTamed R S.Λ :=
  let ⟨_, o⟩ := field.firstJumpProperty_height.exists_ordinary
  let ⟨_, h⟩ := exists_cleared field o descends twisted
  h.isTamed real f

end FiniteCoverTheory.Generic
