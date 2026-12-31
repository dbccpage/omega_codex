import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {γ : Γ p} {ω ζ ρ x : Qp p} {q m l i d j : ℕ} {r r' : ℝ} {S S' : Set (Qp p)}
open PhiModuleTheory.T.CyclotomicGenerator (IsTowerGenerator one_lt_p)
open Finset

def res (γ : Γ p) (ω : Qp p) (q : ℕ) (x : Qp p) : Qp p := ∑ i ∈ range q, ω ^ i * (γ ^ i) x

theorem pow_fix (h : γ x = x) (i : ℕ) : (γ ^ i) x = x := (MulAction.stabilizer (Γ p) x).pow_mem h i

theorem pow_swap : (γ ^ i) ((γ ^ j) x) = (γ ^ j) ((γ ^ i) x) := DFunLike.congr_fun (pow_mul_comm γ i j) x

theorem res_mul (h : γ ρ = ρ) : res γ ω q (ρ * x) = ρ * res γ ω q x := by
  simp only [res, map_mul, pow_fix h, mul_sum, mul_left_comm]

theorem res_shift (hω : ω ^ q = 1) (hx : (γ ^ q) x = x) (d : ℕ) : ω ^ d * res γ ω q ((γ ^ d) x) = res γ ω q x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := (sum_range_succ' (fun i => ω ^ i * (γ ^ i) ((γ ^ d) x)) q).symm.trans (sum_range_succ _ q)
    rw [pow_swap (i := q), hx, hω, pow_zero, pow_zero, AlgEquiv.one_apply, add_left_inj] at this
    rw [← ih, res, res, ← this, mul_sum, mul_sum, pow_succ' γ d]
    exact sum_congr rfl fun i _ => by simp only [pow_succ, AlgEquiv.mul_apply]; ring

theorem root_fix (h : IsTowerGenerator ⊤ m γ) (hζ : ζ ^ p ^ l = 1) : (γ ^ p ^ i) ζ = ζ ↔ ζ ^ p ^ (m + i) = 1 := by
  obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hζ)
  rw [fix_iff (e ▸ IsPrimitiveRoot.orderOf ζ), (h.pow i).nrm, zpow_le_zpow_iff_right₀ one_lt_p, ← orderOf_dvd_iff_pow_eq_one, e,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  omega

theorem root_dvd (hζ : ζ ^ l = 1) : l ∣ q → ζ ^ q = 1 := by rintro ⟨k, rfl⟩; rw [pow_mul, hζ, one_pow]

theorem root_norm (hζ : ζ ^ p ^ l = 1) : ‖ζ‖ = 1 := norm_root (NeZero.ne _) hζ

theorem root_ne (hζ : ζ ^ p ^ l = 1) : ζ ≠ 0 := norm_ne_zero_iff.1 (by simp [root_norm hζ])

theorem root_period (h : IsTowerGenerator ⊤ m γ) (hζ : ζ ^ p ^ l = 1) : p ^ l ∣ q → (γ ^ q) ζ = ζ := by
  rintro ⟨k, rfl⟩; rw [pow_mul]; exact pow_fix ((root_fix h hζ).2 (root_dvd hζ (pow_dvd_pow _ le_add_self))) k

theorem root_ratio (h : IsTowerGenerator ⊤ m γ) (hζ : ζ ^ p ^ (m + (m + d)) = 1) : ∃ ρ, γ ρ = ρ ∧ (γ ^ p ^ d) ζ = ρ * ζ := by
  refine ⟨_, ?_, (div_mul_cancel₀ _ (root_ne hζ)).symm⟩
  rw [pow_add, pow_mul] at hζ
  have : ((γ ^ p ^ d) ζ / ζ) ^ p ^ m = 1 := by rw [div_pow, ← map_pow, (root_fix h hζ).2 hζ, div_self (root_ne hζ)]
  simpa only [pow_zero, pow_one] using (root_fix (i := 0) h this).2 this

theorem res_zero (h : IsTowerGenerator ⊤ m γ) (hζ : ζ ^ p ^ l = 1) (hω : ω ^ p ^ i = 1) (hq : p ^ l ∣ q) (hq' : p ^ i ∣ q) (n : ζ ^ p ^ (m + i) ≠ 1) :
    res γ ω q ζ = 0 := by
  obtain ⟨k, n, e⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ζ ^ p ^ (m + (i + k)) = 1) n
    ⟨l, root_dvd hζ (pow_dvd_pow _ (by omega))⟩
  obtain ⟨ρ, f, e⟩ := root_ratio (d := i + k) h (root_dvd e (pow_dvd_pow _ (by have := h.two; omega)))
  have := res_shift (root_dvd hω hq') (root_period h hζ hq) (p ^ (i + k))
  rw [root_dvd hω (pow_dvd_pow _ le_self_add), one_mul, e, res_mul f] at this
  exact eq_zero_of_mul_eq_self_left (fun o => n ((root_fix h hζ).1 (by rw [e, o, one_mul]))) this

theorem norm_res (h : IsTowerGenerator ⊤ m γ) (hζ : ζ ^ p ^ (m + (m + d)) = 1) (hω : ω ^ p ^ (m + (m + d)) = 1) (hq : p ^ (m + (m + d)) ∣ q) :
    ‖res γ ω q ζ‖ ≤ √p ^ d * ‖(q : Qp p)‖ := by
  have per := root_period h hζ hq
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Qp p, ∀ e, F e = ω ^ e * res γ 1 q ((γ ^ e) ζ / ζ) := ⟨_, fun _ => rfl⟩
  have sq : ‖res γ ω q ζ‖ ^ 2 = ‖∑ e ∈ range q, F e‖ := by
    have := GaussSum.norm_sum_inv (P.Log.norm_p_lt (p := p)) (fun i : Fin q => ω ^ i.1 * (γ ^ i.1) ζ) (n := m + (m + d)) fun i => by
      rw [mul_pow, pow_right_comm, hω, ← map_pow, hζ]; simp
    rw [← sum_range fun i => (ω ^ i * (γ ^ i) ζ)⁻¹, ← sum_range fun i => ω ^ i * (γ ^ i) ζ, ← res] at this
    rw [sq]; nth_rw 1 [← this]
    rw [← norm_mul, sum_mul, sum_congr rfl fun i _ => congrArg _ (res_shift (root_dvd hω hq) per i).symm]
    simp only [hF, res, mul_sum]
    rw [sum_comm]; congr! 3 with e _ i
    have := root_ne hω
    rw [map_div₀, pow_swap, one_pow]; field_simp
  have le (e) : ‖F e‖ ≤ ‖(q : Qp p)‖ := by
    have r : ((γ ^ e) ζ / ζ) ^ p ^ (m + (m + d)) = 1 := by rw [div_pow, ← map_pow, hζ]; simp
    rw [hF, norm_mul, norm_pow, root_norm hω, one_pow, one_mul]
    generalize (γ ^ e) ζ / ζ = ξ at r
    by_cases o : ξ ^ p ^ (m + 0) = 1
    · have f := (root_fix h r).2 o
      rw [pow_zero, pow_one] at f
      simp only [res, pow_fix f]; simp [root_norm r]
    · simp [res_zero h r (one_pow _) hq (one_dvd _) o]
  obtain ⟨ρ, f, e⟩ := root_ratio h hζ
  have it (k) : (γ ^ (p ^ d * k)) ζ = ρ ^ k * ζ := by
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add_one, pow_add, AlgEquiv.mul_apply, e, map_mul, ih, pow_fix f]; ring
  have sum (k) : ∑ e ∈ range (p ^ d * k), F e = (∑ i ∈ range k, (ω ^ p ^ d * ρ) ^ i) * ∑ e ∈ range (p ^ d), F e := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add_one, sum_range_add, ih, sum_range_succ, add_mul, add_right_inj, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hF, hF, add_comm, pow_add γ, AlgEquiv.mul_apply, it, map_mul, map_pow, pow_fix f, mul_div_assoc, res_mul (by rw [map_pow, f])]; ring
  obtain ⟨k, rfl⟩ := (pow_dvd_pow p (show d ≤ _ by omega)).trans hq
  have one : (ω ^ p ^ d * ρ) ^ k = 1 := by
    rw [mul_pow, ← pow_mul, root_dvd hω hq, one_mul, ← mul_eq_right₀ (root_ne hζ), ← it, per]
  have geo : ‖∑ i ∈ range k, (ω ^ p ^ d * ρ) ^ i‖ ≤ ‖(k : Qp p)‖ := by
    by_cases o : ω ^ p ^ d * ρ = 1
    · simp [o]
    · simp [geom_sum_eq o, one]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sq, sum]
  refine (norm_mul_le_of_le geo (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun e _ => le e)).trans_eq ?_
  have := NeZero.ne (p : ℝ)
  rw [mul_pow, pow_right_comm, Real.sq_sqrt p.cast_nonneg, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, PhiModuleTheory.T.AverageBounds.norm_natCast_p_algClosure, inv_pow]
  field_simp

variable (p) in
def bound (n j : ℕ) : ℝ := √p ^ n * (p ^ n) ^ j / ‖(j ! : Qp p)‖

theorem fac_pos (j : ℕ) : 0 < ‖(j ! : Qp p)‖ := by simp [j.factorial_ne_zero]

theorem bound_pos (n j : ℕ) : 0 < bound p n j := by have := hp.out.pos; have := fac_pos (p := p) j; unfold bound; positivity

def Small (j : ℕ) (r : ℝ) (S : Set (Qp p)) : Prop :=
  ∀ᶠ γ : Γ p in 𝓝 1, ∀ m, IsTowerGenerator ⊤ m γ → ∀ᶠ n in atTop, ∀ ω : Qp p, ω ^ p ^ (n - m) = 1 → ∀ x ∈ S,
    ∀ᶠ q in atTop, ‖res γ ω q ! x‖ ≤ r * bound p n j * (‖(q ! : Qp p)‖ / p ^ m)

theorem Small.mono (h : Small j r S) (l : S' ⊆ S) : Small j r S' :=
  Eventually.mono h fun _ h m g => (h m g).mono fun _ h ω o x hx => h ω o x (l hx)

theorem Small.iUnion {ι : Type} [Finite ι] {S : ι → Set (Qp p)} (h : ∀ i, Small j r (S i)) : Small j r (⋃ i, S i) :=
  (Filter.eventually_all.2 h).mono fun _ h m g => (Filter.eventually_all.2 fun i => h i m g).mono fun _ h ω o x hx =>
    (Set.mem_iUnion.1 hx).elim fun i => h i ω o x

theorem Small.union (h : Small j r S) (h' : Small j r S') : Small j r (S ∪ S') := by
  rw [Set.union_eq_iUnion]; exact .iUnion (Bool.forall_bool.2 ⟨h', h⟩)

theorem Small.span (h : Small j r S) (r0 : 0 ≤ r) : Small j r (Submodule.span ℤ_[p] S : Set (Qp p)) :=
  Eventually.mono h fun γ h m g => (h m g).mono fun n h ω o x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact h ω o x hx
    | zero => exact .of_forall fun q => by have := bound_pos (p := p) n j; simp only [res, map_zero, mul_zero, sum_const_zero, norm_zero]; positivity
    | add x y _ _ a b =>
      filter_upwards [a, b] with q a b
      simpa only [res, map_add, mul_add, sum_add_distrib] using (norm_add_le_max _ _).trans (max_le a b)
    | smul c x _ a =>
      refine a.mono fun q => le_trans ?_
      rw [Algebra.smul_def, res_mul (galois_apply_algebraMap_padicInt γ c), norm_mul, norm_algebraMap_padicInt₆]; exact mul_le_of_le_one_left (norm_nonneg _) c.2

theorem Small.succ (h : Small j r S) (r0 : 0 < r') : Small (j + 1) r' S := Eventually.mono h fun γ h m g => by
  filter_upwards [h m g, (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_p (p := p))).const_mul_atTop r0).atTop_div_const
    (fac_pos (p := p) (j + 1))).eventually_ge_atTop (r / ‖(j ! : Qp p)‖)] with n h l ω o x hx
  refine (h ω o x hx).mono fun q h => h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold bound; linear_combination (√p ^ n * ((p : ℝ) ^ n) ^ j) * l

def IsRoot (ζ a : Qp p) : Prop := (∃ l, ζ ^ p ^ l = 1) ∧ ∀ l, ζ ^ p ^ l = 1 → ‖a‖ ≤ p ^ l

theorem ev_dvd (h : 0 < l) : ∀ᶠ q in atTop, l ∣ q ! := (eventually_ge_atTop l).mono fun _ => Nat.dvd_factorial h

theorem near_fix (e : Qp p) : ∀ᶠ γ : Γ p in 𝓝 1, γ e = e := (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) e).mem_nhds rfl

theorem small_roots {e : Qp p} (he : ‖e‖ ≤ r) :
    Small j r {x : Qp p | ∃ (ζ : Qp p) (a : ℚ), IsRoot ζ a ∧ x = e * (ζ * (a ^ j / j !))} := by
  have r0 := (norm_nonneg _).trans he
  filter_upwards [near_fix e] with γ f m g
  filter_upwards [eventually_ge_atTop (m + m)] with n hn ω o
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (m + d) := ⟨n - (m + m), by omega⟩
  rw [Nat.add_sub_cancel_left] at o
  rintro _ ⟨ζ, a, ⟨⟨l, hl⟩, ha⟩, rfl⟩
  have P := hp.out.pos
  filter_upwards [ev_dvd (pow_pos P l), ev_dvd (pow_pos P (m + d)), ev_dvd (pow_pos P (m + (m + d)))] with q q1 q2 q3
  rw [res_mul f, mul_comm ζ, res_mul (by simp), norm_mul, norm_mul, norm_div, norm_pow]
  by_cases hζ : ζ ^ p ^ (m + (m + d)) = 1
  · grw [he, ha _ hζ, norm_res g hζ (root_dvd o (pow_dvd_pow _ le_add_self)) q3]
    rw [bound, pow_add √_, pow_add √_, ← mul_assoc (√p ^ m), ← mul_pow, Real.mul_self_sqrt p.cast_nonneg]
    apply le_of_eq; field_simp
  · have := bound_pos (p := p) (m + (m + d)) j
    rw [res_zero g hl o q1 q2 hζ, norm_zero, mul_zero, mul_zero]; positivity

end ArtinSoluble.C.Deep
