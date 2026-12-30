import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Topology

variable {l : ℕ} {K : Type} [NormedField K]

variable (l) in
def HasSlope (f : ℕ → K) (a : K) : Prop :=
  Tendsto (fun k : ℕ => (f (l ^ k) - f 0) / (l : K) ^ k) (hyperfilter ℕ) (𝓝 a)

section linear
variable {f f' : ℕ → K} {a a' : K}

lemma hasSlope_const (c : K) : HasSlope l (fun _ => c) 0 := by
  simp [HasSlope]

lemma HasSlope.unique (h : HasSlope l f a) (h' : HasSlope l f a') : a = a' := tendsto_nhds_unique h h'

lemma HasSlope.add (h : HasSlope l f a) (h' : HasSlope l f' a') :
    HasSlope l (fun n => f n + f' n) (a + a') :=
  (Tendsto.add h h').congr fun k => by ring

lemma HasSlope.const_mul (h : HasSlope l f a) (c : K) : HasSlope l (fun n => c * f n) (c * a) :=
  (Tendsto.const_mul c h).congr fun k => by ring

lemma HasSlope.sum {ι : Type} (t : Finset ι) {f : ι → ℕ → K} {a : ι → K}
    (h : ∀ i, HasSlope l (f i) (a i)) : HasSlope l (fun n => ∑ i ∈ t, f i n) (∑ i ∈ t, a i) :=
  (tendsto_finsetSum t fun i _ => h i).congr fun k => by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]

end linear

variable [Fact l.Prime] [Algebra ℤ_[l] K] [NormSMulClass ℤ_[l] K]

lemma norm_algebraMap_eq (c : ℤ_[l]) : ‖algebraMap ℤ_[l] K c‖ = ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]

lemma norm_prime : ‖(l : K)‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℤ_[l] K), norm_algebraMap_eq, PadicInt.norm_p]

lemma prime_ne_zero : (l : K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_prime]
  simpa using (Fact.out : l.Prime).ne_zero

lemma norm_div_prime_pow_le (c : ℤ_[l]) {k d : ℕ} (h : k ≤ d) :
    ‖algebraMap ℤ_[l] K c / (l : K) ^ k‖ ≤ (l : ℝ) ^ d := by
  rw [norm_div, norm_pow, norm_prime, norm_algebraMap_eq, inv_pow, div_inv_eq_mul]
  exact (mul_le_of_le_one_left (by positivity) c.norm_le_one).trans
    (pow_le_pow_right₀ (mod_cast (Fact.out : l.Prime).one_le) h)

variable (l) in
include l in
lemma one_le_mul_norm_natCast {m : ℕ} (hm : 0 < m) : 1 ≤ m * ‖(m : K)‖ := by
  have hl : l.Prime := Fact.out
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' l hl.ne_one
  have h1 : ‖(u : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℤ_[l] K), norm_algebraMap_eq]
    exact PadicInt.norm_natCast_eq_one_iff.2 (hl.coprime_iff_not_dvd.2 hu)
  have h0 : (l : ℝ) ≠ 0 := mod_cast hl.ne_zero
  push_cast
  rw [norm_mul, norm_pow, norm_prime, h1, inv_pow]
  field_simp
  exact_mod_cast Nat.pos_of_mul_pos_left hm

lemma HasSlope.mul {f f' : ℕ → K} {a a' : K} (h : HasSlope l f a) (h' : HasSlope l f' a') :
    HasSlope l (fun n => f n * f' n) (a * f' 0 + f 0 * a') := by
  have h0 : Tendsto (fun k : ℕ => (l : K) ^ k) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_prime]
      exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : l.Prime).one_lt))).mono_left
      Nat.hyperfilter_le_atTop
  have := ((Tendsto.mul_const (f' 0) h).add (Tendsto.const_mul (f 0) h')).add
    (h0.mul (Tendsto.mul h h'))
  rw [zero_mul, add_zero] at this
  refine this.congr fun k => ?_
  have : (l : K) ≠ 0 := prime_ne_zero
  field_simp
  ring

variable {A : Type} [Ring A] [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A]

open Polynomial

variable (l A) in
lemma exists_degree_bound : ∃ d : ℕ, ∀ a : A, ∀ b ∈ Algebra.adjoin ℤ_[l] {a},
    ∃ c : Fin (d + 1) → ℤ_[l], b = ∑ k, c k • a ^ k.val := by
  refine ⟨(⊤ : Submodule ℤ_[l] A).spanFinrank, fun a b hb => ?_⟩
  obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hb
  obtain ⟨p, hp, hd, h0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero ℤ_[l] (Algebra.lmul ℤ_[l] A a)
  rw [aeval_algHom_apply, map_eq_zero_iff _ Algebra.lmul_injective] at h0
  refine ⟨fun k => (q %ₘ p).coeff k, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root (p := q) h0,
    aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le q hp).trans hd.le)),
    Finset.sum_range]

lemma mem_adjoin_add_smul {S Y : A} (hY : Y ∈ Algebra.adjoin ℤ_[l] {S}) :
    S ∈ Algebra.adjoin ℤ_[l] {S + (l : ℤ_[l]) • Y} := by
  obtain ⟨y, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hY
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[l])
    (N' := (Algebra.adjoin ℤ_[l] {S}).toSubmodule) (N := (Algebra.adjoin ℤ_[l] _).toSubmodule)
    (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) (fun b hb => ?_)
    (Algebra.self_mem_adjoin_singleton _ S)
  obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hb
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub X (X + (l : ℤ_[l]) • y) (q.map C)
  rw [eval_map, eval_map, eval₂_C_X] at hz
  have : q = q.comp (X + (l : ℤ_[l]) • y) + (l : ℤ_[l]) • (-y * z) := by
    simp only [comp, smul_eq_C_mul] at hz ⊢
    linear_combination hz
  rw [this, map_add, map_smul, aeval_comp, map_add, map_smul, aeval_X]
  exact Submodule.add_mem_sup (aeval_mem_adjoin_singleton _ _)
    (Submodule.smul_mem_smul PadicInt.p_nonunit (aeval_mem_adjoin_singleton _ _))

variable (K) in
theorem exists_logarithm (hl : l ≠ 2) (S : A) : ∃ T ∈ Algebra.adjoin ℤ_[l] {S},
    S ∈ Algebra.adjoin ℤ_[l] {T} ∧
      ∀ φ : A →ₗ[ℤ_[l]] K, HasSlope l (fun n => φ ((1 + (l : ℤ_[l]) • S) ^ n)) (l * φ T) := by
  have hp : l.Prime := Fact.out
  obtain ⟨d, hd⟩ := exists_degree_bound l A
  have key (k : ℕ) : ∃ c : Fin (d + 1) → ℤ_[l], (1 + (l : ℤ_[l]) • S) ^ l ^ k =
      1 + ((l : ℤ_[l]) ^ k * l) • (S + (l : ℤ_[l]) • ∑ i, c i • S ^ i.val) := by
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (l : ℤ_[l][X])) (v := l) hp dvd_rfl
      (by rw [← pow_three']; exact pow_dvd_pow _ (by have := hp.two_le; omega)) X k
    obtain ⟨c, hc⟩ := hd S _ (aeval_mem_adjoin_singleton ℤ_[l] S (p := y))
    refine ⟨c, ?_⟩
    rw [← hc]
    simpa [-smul_add, Algebra.smul_def] using congrArg (aeval S) hy
  choose c hc using key
  obtain ⟨e, he⟩ : ∃ e, Tendsto c (hyperfilter ℕ) (𝓝 e) := ⟨_, ((hyperfilter ℕ).map c).le_nhds_lim⟩
  have hS := Algebra.self_mem_adjoin_singleton ℤ_[l] S
  have hY : ∑ i, e i • S ^ i.val ∈ Algebra.adjoin ℤ_[l] {S} :=
    sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem hS _) _
  refine ⟨_, add_mem hS (Subalgebra.smul_mem _ hY _), mem_adjoin_add_smul hY, fun φ => ?_⟩
  have : Continuous fun e : Fin (d + 1) → ℤ_[l] =>
      l * φ (S + (l : ℤ_[l]) • ∑ i, e i • S ^ i.val) := by
    simp only [map_add, map_smul, map_sum]
    fun_prop
  refine ((this.tendsto e).comp he).congr fun k => ?_
  have : (l : K) ≠ 0 := prime_ne_zero
  dsimp only [Function.comp]
  rw [hc, pow_zero, map_add φ 1, add_sub_cancel_left, map_smul, Algebra.smul_def _ (φ _), map_mul,
    map_pow, map_natCast]
  field_simp

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
