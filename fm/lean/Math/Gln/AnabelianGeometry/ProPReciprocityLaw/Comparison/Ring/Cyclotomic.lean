import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Action
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax
open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (S : LocalData K)
  {ε : ℕ → ℂ_[p]} (hε : IsRootSystem ε) {σ : ℂ_[p] ≃+* ℂ_[p]}

section roots
include hε

theorem root_add_pow (k m : ℕ) : ε (k + m) ^ p ^ m = ε k := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, (hε _).2, ih]

theorem norm_root (n : ℕ) : ‖ε n‖ ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ n)), ← norm_pow, (hε n).1.pow_eq_one,
    norm_one]

theorem norm_root_sub_one (n : ℕ) : ‖ε n - 1‖ < 1 := by
  have h1 := norm_sub_le_of (norm_root hε n) norm_one.le
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (R := unitBall ℂ_[p]) hp.out ⟨_, h1⟩ 1 n
  replace hr : (ε n - 1 + 1) ^ p ^ n = (ε n - 1) ^ p ^ n + 1 ^ p ^ n + p * (ε n - 1) * 1 * r :=
    congrArg Subtype.val hr
  rw [sub_add_cancel, (hε n).1.pow_eq_one, one_pow] at hr
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ n)), ← norm_pow,
    show (ε n - 1) ^ p ^ n = -(p * (ε n - 1) * r) by linear_combination -hr, norm_neg]
  exact (norm_mul_le_of (norm_mul_le_of le_rfl h1) r.2).trans_lt norm_prime_lt_one

end roots

theorem tendsto_toZModPow (c : ℤ_[p]) :
    Tendsto (fun n => ((c.toZModPow n).val : K)) atTop (𝓝 (ofInt K c)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))))
  rw [← map_natCast (ofInt K), ← map_sub, ofInt, RingHom.comp_apply, norm_algebraMap', ← norm_pow,
    Padic.norm_p_pow]
  refine (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 ?_
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

namespace LocalData

theorem logAt_pow {x : S.B} (hx : ‖x - 1‖ < 1) (n : ℕ) :
    ‖x ^ n - 1‖ < 1 ∧ logAt K (x ^ n) = n • logAt K x := by
  induction n with
  | zero => simpa using logAt_mul (K := K) p (x := (1 : S.B)) (y := 1) (by simp) (by simp)
  | succ n ih =>
    rw [pow_succ, logAt_mul p ih.1 hx, ih.2, succ_nsmul,
      show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((norm_mul_le_of le_rfl (norm_le_of_sub hx.le norm_one.le)).trans_lt ih.1) hx), rfl⟩

theorem dvd_logAt_sub {x : S.B} {k : ℕ} (hx : ‖x - 1‖ < 1) (h : S.u ^ k ∣ x - 1) :
    S.u ^ (k * 2) ∣ logAt K x - (x - 1) := by
  have := ((isConvergent_log (K := K) p).hasSum (a := fun _ => x - 1) (by rwa [pi_norm_const])).sub
    (hasSum_ite_eq (Finsupp.single () 1) (x - 1))
  refine (S.isClosed_dvd _).mem_of_tendsto this (.of_forall fun s => Finset.dvd_sum fun d _ => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, d = .single () n := ⟨_, d.unique_single⟩
  simp only [(Finsupp.single_injective ()).eq_iff, Fintype.prod_unique, Finsupp.single_eq_same,
    ← PowerSeries.coeff_def (Finsupp.single_eq_same (a := ()) (b := n))]
  obtain _ | _ | n := n
  · simp
  · simp
  · rw [if_neg (by omega), sub_zero, pow_mul]
    exact dvd_smul_of_dvd _ (pow_dvd_pow_of_dvd_of_le h (by omega))

def epsilonFlat (m : ℕ) : S.tilt :=
  ⟨fun n => ε (S.f * n + m), fun n => ⟨norm_root hε _, by
    simpa only [q, mul_add_one, add_right_comm] using root_add_pow hε (S.f * n + m) S.f⟩⟩

def epsilon (m : ℕ) : S.B := S.of (S.teich (S.epsilonFlat hε m))

theorem epsilon_mem (m : ℕ) : S.epsilon hε m ∈ S.A := (Integral.teich _).mem

@[simp] theorem θ_epsilon (m : ℕ) : S.θ (S.epsilon hε m) = ε m := by
  rw [epsilon, θ_of, ghost_succ_teich]
  exact congrArg ε (by simp)

theorem epsilon_pow (m : ℕ) : S.epsilon hε m ^ p ^ m = S.epsilon hε 0 := by
  rw [epsilon, ← map_pow, ← map_pow, epsilon, show S.epsilonFlat hε m ^ p ^ m = S.epsilonFlat hε 0 from
    Subtype.ext (funext fun n => root_add_pow hε (S.f * n) m)]

theorem norm_epsilon_sub_one (m : ℕ) : ‖S.epsilon hε m - 1‖ < 1 :=
  (norm_le_of_mem (sub_mem (S.epsilon_mem hε m) (one_mem _))).trans_lt
    (max_lt S.norm_lt_one (by simpa using norm_root_sub_one hε m))

theorem u_dvd_epsilon_sub_one : S.u ∣ S.epsilon hε 0 - 1 :=
  θ_eq_zero.1 (by simpa [sub_eq_zero] using (hε 0).1.pow_eq_one)

theorem epsilon_ne_one : S.epsilon hε 0 ≠ 1 := fun h => by
  obtain ⟨G, hG, -⟩ := S.exists_extension _ (norm_ghost_le_norm zero_le_one)
  have h1 : G (S.epsilon hε S.f) = 1 := by
    rw [epsilon, hG, ghost_teich]
    simpa [epsilonFlat, q] using (hε S.f).1.pow_eq_one
  have := geom_sum_mul (S.epsilon hε S.f) (p ^ S.f)
  rw [epsilon_pow, h, sub_self, mul_eq_zero, sub_eq_zero] at this
  rcases this with h | h
  · simpa [h1, hp.out.ne_zero] using congrArg G h
  · exact (hε S.f).1.ne_one S.one_lt_q (by simpa using congrArg S.θ h)

def t : S.B := logAt K (S.epsilon hε 0)

theorem smul_logAt_epsilon (m : ℕ) : p ^ m • logAt K (S.epsilon hε m) = S.t hε := by
  rw [← (S.logAt_pow (S.norm_epsilon_sub_one hε m) _).2, epsilon_pow, t]

theorem pow_dvd_t (k : ℕ) : S.u ^ k ∣ S.t hε ↔ S.u ^ k ∣ S.epsilon hε 0 - 1 := by
  have key {k m} (h : S.u ^ k ∣ S.epsilon hε 0 - 1) (hm : m ≤ k * 2) :=
    dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow S.u hm).trans (S.dvd_logAt_sub (S.norm_epsilon_sub_one hε 0) h))
  refine ⟨fun h => ?_, fun h => (key h (by omega)).2 h⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using S.u_dvd_epsilon_sub_one hε
    · exact (key (ih ((pow_dvd_pow _ k.le_succ).trans h)) (by omega)).1 h

theorem t_ne_zero : S.t hε ≠ 0 := fun h => S.epsilon_ne_one hε <| sub_eq_zero.1 <|
  eq_zero_of_forall_dvd fun n => (S.pow_dvd_t hε n).1 (by rw [h]; exact dvd_zero _)

theorem tendsto_logAt {a : ℕ → S.B} {k : ℕ → ℕ} {c : K} (ha : ∀ n, a n ∈ S.A)
    (hk : ∀ n, ‖S.θ (a n) - ε n ^ k n‖ ≤ ‖S.π‖) (hc : Tendsto (fun n => (k n : K)) atTop (𝓝 c)) :
    Tendsto (fun n => p ^ n • logAt K (a n)) atTop (𝓝 (c • S.t hε)) := by
  obtain ⟨M, hM⟩ := exists_norm_logAt_sub_le (K := K) (B := S.B) p S.norm_lt_one
  refine (hc.smul_const (S.t hε)).congr_dist (squeeze_zero (g := fun n => ‖(p : K)‖ ^ n * M)
    (fun _ => dist_nonneg) (fun n => ?_) ?_)
  · obtain ⟨h, e⟩ := S.logAt_pow (S.norm_epsilon_sub_one hε n) (k n)
    rw [dist_eq_norm, Nat.cast_smul_eq_nsmul, ← S.smul_logAt_epsilon hε n, smul_comm, ← e, ← smul_sub,
      ← Nat.cast_smul_eq_nsmul K, norm_smul, Nat.cast_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left
      (hM _ _ h (norm_sub_le_of_θ (pow_mem (S.epsilon_mem hε n) _) (ha n) ?_)) (by positivity)
    rw [norm_sub_rev, map_pow, θ_epsilon]
    exact hk n
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : K)) norm_prime_lt_one).mul_const M

theorem gal_t [Normal ℚ_[p] K] (hσ : FixesResidues K σ) :
    S.gal σ (S.t hε) = ofInt K (cyclotomicCharacter ℂ_[p] p σ) • S.t hε := by
  have h (n) := S.gal_mem hσ (S.epsilon_mem hε n)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_)
    (S.tendsto_logAt hε (fun n => (h n).1) (fun n => ?_) (tendsto_toZModPow _))
  · rw [← S.smul_logAt_epsilon hε n, map_nsmul, logAt, map_evalAt _ (S.continuous_gal σ)
      (isConvergent_log p) (by rw [pi_norm_const]; exact S.norm_epsilon_sub_one hε n)]
    simp only [logAt, Function.comp_def, map_sub, map_one]
  · rw [← cyclotomicCharacter.spec p σ _ (hε n).1.pow_eq_one]
    simpa only [θ_epsilon] using (h n).2

end LocalData
end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax
