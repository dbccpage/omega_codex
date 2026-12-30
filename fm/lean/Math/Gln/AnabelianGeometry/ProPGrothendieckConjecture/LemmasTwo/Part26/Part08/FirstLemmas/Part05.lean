import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter Polynomial Finset
open ProPGrothendieck.CurveTowers.F (st_le st_sum abv_sub_le_of_le g2_nz)
open ProPGrothendieck.CurveTowers.C (norm_natCast_prime_eq_inv₂ norm_prime_eq_norm_primitiveRoot_sub_one_pow)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
def integersSubring : Subring (Qb p) where
  carrier := {c | ‖c‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := norm_zero.le.trans zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
theorem dp_fac {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (n : ℕ) : ‖(ζ - 1) ^ n / n.factorial‖ ≤ 1 := by
  obtain ⟨m, e⟩ := pow_padicValNat_dvd (p := p) (n := n.factorial)
  have c : ¬ p ∣ m := fun h => pow_succ_padicValNat_not_dvd (p := p) n.factorial_ne_zero (by
    rw [pow_succ]; nth_rw 2 [e]; exact Nat.mul_dvd_mul_left _ h)
  have m1 : ‖(m : Qb p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p))]
    exact (PadicAlgCl.norm_extends p _).trans (Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 c))
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [e, Nat.cast_mul, norm_mul, m1, mul_one, Nat.cast_pow, norm_pow, norm_pow, norm_prime_eq_norm_primitiveRoot_sub_one_pow z, ← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (g2_nz z).1.le (by rw [sub_one_mul_padicValNat_factorial]; exact Nat.sub_le _ _)
variable {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ)
def DpB (E : Submodule (Qb p) F) (A : Module.End (Qb p) F) (r : ℝ) : Prop := ∀ a ∈ E, A a ∈ E ∧ v (A a) ≤ r * v a
variable {v} {E : Submodule (Qb p) F} {A B : Module.End (Qb p) F} {r s : ℝ}
theorem dp_mul (a : DpB v E A r) (b : DpB v E B s) (r0 : 0 ≤ r) : DpB v E (A * B) (r * s) := fun x h =>
  ⟨(a _ (b x h).1).1, (a _ (b x h).1).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b x h).2 r0)⟩
theorem dp_mono (a : DpB v E A r) (l : r ≤ s) : DpB v E A s := fun x h => ⟨(a x h).1, (a x h).2.trans (mul_le_mul_of_nonneg_right l (v.nonneg _))⟩
variable (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
section
include hv
theorem dp_add (a : DpB v E A r) (b : DpB v E B r) : DpB v E (A + B) r := fun x h => ⟨add_mem (a x h).1 (b x h).1, st_le hv (a x h).2 (b x h).2⟩
theorem dp_sub (a : DpB v E A r) (b : DpB v E B r) : DpB v E (A - B) r := fun x h => ⟨sub_mem (a x h).1 (b x h).1, abv_sub_le_of_le hv (a x h).2 (b x h).2⟩
end
include hc
theorem abs_smul_eq_norm_mul (c : Qb p) (a : F) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, map_mul, hc]
theorem dp_c (c : Qb p) : DpB v E (algebraMap _ _ c) ‖c‖ := fun x h => ⟨E.smul_mem c h, (abs_smul_eq_norm_mul hc c x).le⟩
include hv
theorem dp_int (a : DpB v E A 1) (g : (integersSubring p)[X]) : DpB v E (aeval A (g.map (integersSubring p).subtype)) 1 := by
  induction g using Polynomial.induction_on with
  | C c => rw [map_C, aeval_C]; exact dp_mono (dp_c hc _) c.2
  | add f g i j => rw [Polynomial.map_add, map_add]; exact dp_add hv i j
  | monomial n c i =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, map_X, aeval_X]
    simpa using dp_mul i a zero_le_one
theorem dp_root {i : ℕ} (a : DpB v E (A - i) r) (r1 : r ≤ 1) (rp : ‖(p : Qb p)‖ ≤ r) (M : ℕ) (g : (integersSubring p)[X]) (h : ∀ j < M, g.eval ((i + p * j : ℕ) : integersSubring p) = 0) :
    DpB v E (aeval A (g.map (integersSubring p).subtype)) (r ^ M) := by
  induction M generalizing g with
  | zero =>
    refine dp_int hv hc ?_ g
    have := dp_add hv (dp_mono a r1) (dp_mono (dp_c hc (i : Qb p)) (IsUltrametricDist.norm_natCast_le_one _ i))
    rwa [map_natCast, sub_add_cancel] at this
  | succ M ih =>
    obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 (h M M.lt_succ_self)
    rw [Polynomial.map_mul, map_mul, pow_succ']
    refine dp_mul ?_ (ih f fun j l => ?_) ((norm_nonneg _).trans rp)
    · have := dp_sub hv a (dp_mono (dp_c hc ((p : Qb p) * M)) ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ M)).trans rp)))
      convert this using 1
      simp [sub_sub]
    · have := h j (by omega)
      rw [eval_mul, eval_sub, eval_X, eval_C] at this
      refine (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => ?_)
      have := hp.1.pos
      have := Nat.eq_of_mul_eq_mul_left this (Nat.add_left_cancel (Nat.cast_injective e))
      omega
theorem dp_pert (K : ℝ) (K0 : 0 ≤ K) (g : (Qb p)[X]) : ∃ M ≥ (0 : ℝ), ∀ (E : Submodule (Qb p) F) (A B : Module.End (Qb p) F) (γ : ℝ), 0 ≤ γ → DpB v E A K → DpB v E B K → DpB v E (A - B) γ →
    DpB v E (aeval A g) M ∧ DpB v E (aeval A g - aeval B g) (γ * M) := by
  induction g using Polynomial.induction_on with
  | C c =>
    refine ⟨‖c‖, norm_nonneg _, fun E A B γ g0 _ _ _ => ⟨by rw [aeval_C]; exact dp_c hc c, ?_⟩⟩
    rw [aeval_C, aeval_C, sub_self, ← map_zero (algebraMap (Qb p) _)]
    exact dp_mono (dp_c hc 0) (by rw [norm_zero]; positivity)
  | add f g i j =>
    obtain ⟨M, M0, i⟩ := i
    obtain ⟨N, N0, j⟩ := j
    refine ⟨M + N, by positivity, fun E A B γ g0 a b c => ?_⟩
    obtain ⟨i1, i2⟩ := i E A B γ g0 a b c
    obtain ⟨j1, j2⟩ := j E A B γ g0 a b c
    rw [map_add, map_add, add_sub_add_comm]
    exact ⟨dp_add hv (dp_mono i1 (by linarith)) (dp_mono j1 (by linarith)), dp_add hv (dp_mono i2 (by nlinarith)) (dp_mono j2 (by nlinarith))⟩
  | monomial n c i =>
    obtain ⟨M, M0, i⟩ := i
    refine ⟨M * K + M, by positivity, fun E A B γ g0 a b c => ?_⟩
    obtain ⟨i1, i2⟩ := i E A B γ g0 a b c
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X]
    refine ⟨dp_mono (dp_mul i1 a M0) (by linarith), ?_⟩
    have := dp_add hv (dp_mono (s := γ * (M * K + M)) (dp_mul i1 c M0) (by nlinarith [mul_nonneg M0 K0])) (dp_mono (dp_mul i2 b (by positivity)) (by nlinarith [mul_nonneg M0 g0]))
    convert this using 1
    noncomm_ring
omit hv hc in
theorem dp_ser (ζ : Qb p) (N : ℕ) (a : F) : ∑ n ∈ range N, ((ζ - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval A a =
    aeval A (∑ n ∈ range N, C ((ζ - 1) ^ n / n.factorial) * descPochhammer (Qb p) n) a := by
  rw [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, aeval_C, ← descPochhammer_map (algebraMap ℤ (Qb p)), aeval_map_algebraMap]
  rfl
theorem dp_eig {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {i : ℕ} (a : DpB v E (A - i) r) (r1 : r ≤ 1) (rp : ‖(p : Qb p)‖ ≤ r) (M N : ℕ) (l : i + p * M ≤ N) :
    DpB v E (aeval A (∑ n ∈ range N, C ((ζ - 1) ^ n / n.factorial) * descPochhammer (Qb p) n) - algebraMap _ _ (ζ ^ i)) (r ^ M) := by
  have z1 : ‖ζ ^ i‖ ≤ 1 := (z.isOfFinOrder hp.1.ne_zero).pow.norm_eq_one.le
  have := dp_root hv hc a r1 rp M (∑ n ∈ range N, C ⟨_, dp_fac z n⟩ * descPochhammer _ n - C ⟨_, z1⟩) fun j h => by
    apply Subtype.val_injective
    have l' : i + p * j + 1 ≤ N := by nlinarith [hp.1.pos]
    have e : ζ ^ i = ((ζ - 1) + 1) ^ (i + p * j) := by rw [sub_add_cancel, pow_add, pow_mul, z.pow_eq_one, one_pow, mul_one]
    generalize i + p * j = x at l' e
    simp only [eval_sub, eval_C, eval_finsetSum, eval_mul, descPochhammer_eval_eq_descFactorial]
    push_cast
    rw [e, add_pow, sub_eq_zero, eq_comm]
    refine sum_subset_zero_on_sdiff (range_subset_range.2 l') (fun n m => ?_) fun n _ => ?_
    · rw [Nat.descFactorial_of_lt (by simpa using (mem_sdiff.1 m).2), Nat.cast_zero, mul_zero]
    · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  convert this using 1
  simp [Polynomial.map_sum, descPochhammer_map]
theorem dp_dec {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {σ : Module.End (Qb p) F} (h : DpB v E σ 1) (h1 : ∀ a ∈ E, (σ ^ p) a = a) (r0 : 0 ≤ r)
    (b : ∀ i < p, DpB v (E ⊓ σ.eigenspace (ζ ^ i)) A r) : DpB v E A (p * r) := by
  intro a m
  have z' := z.inv
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have n1 : ∀ i, ‖ζ⁻¹ ^ i‖ = 1 := fun i => (z'.isOfFinOrder hp.1.ne_zero).pow.norm_eq_one
  have k : ∀ j, DpB v E (σ ^ j) 1 := fun j => by simpa using dp_int hv hc h (X ^ j)
  let e : ℕ → F := fun i => ∑ j ∈ range p, (ζ⁻¹ ^ i) ^ j • (σ ^ j) a
  have e1 : ∀ i, e i ∈ E ⊓ σ.eigenspace (ζ ^ i) ∧ v (e i) ≤ v a := fun i => by
    refine ⟨⟨sum_mem fun j _ => E.smul_mem _ (k j a m).1, Module.End.mem_eigenspace_iff.2 ?_⟩, st_sum hv _ _ (v.nonneg _) fun j _ => ?_⟩
    · have := congrArg (· a) (mul_geom_sum (ζ⁻¹ ^ i • σ) p)
      simp only [_root_.smul_pow, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply, h1 a m] at this
      rw [pow_right_comm _ i p, z'.pow_eq_one, one_pow, one_smul, sub_self, sub_eq_zero, inv_pow, inv_smul_eq_iff₀ (pow_ne_zero _ (z.ne_zero hp.1.ne_zero)), ← inv_pow] at this
      exact this
    · rw [abs_smul_eq_norm_mul hc, ← pow_mul, n1, one_mul]
      simpa using (k j a m).2
  have e2 : a = (p : Qb p)⁻¹ • ∑ i ∈ range p, e i := by
    rw [eq_inv_smul_iff₀ p0, sum_comm, sum_eq_single 0 (fun j l j0 => ?_) fun l => absurd (mem_range.2 hp.1.pos) l]
    · simp [Algebra.smul_def]
    · rw [← sum_smul]
      simp only [pow_right_comm _ _ j]
      rw [(z'.pow_of_coprime j (Nat.coprime_of_lt_prime j0 (mem_range.1 l) hp.1).symm).geom_sum_eq_zero hp.1.one_lt, zero_smul]
  have e3 : A a = (p : Qb p)⁻¹ • ∑ i ∈ range p, A (e i) := by nth_rw 1 [e2]; rw [map_smul, map_sum]
  rw [e3, abs_smul_eq_norm_mul hc, norm_inv, norm_natCast_prime_eq_inv₂, inv_inv, mul_assoc]
  exact ⟨E.smul_mem _ (sum_mem fun i l => (b i (mem_range.1 l) _ (e1 i).1).1.1), mul_le_mul_of_nonneg_left (st_sum hv _ _ (by positivity) fun i l =>
    (b i (mem_range.1 l) _ (e1 i).1).2.trans (mul_le_mul_of_nonneg_left (e1 i).2 r0)) (Nat.cast_nonneg _)⟩
theorem dp_core {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (r1 : r < 1) (rp : ‖(p : Qb p)‖ ≤ r) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ N in atTop, ∃ γ > 0, γ ≤ 1 ∧ ∀ (E : Submodule (Qb p) F) (A θ σ : Module.End (Qb p) F),
    DpB v E σ 1 → (∀ a ∈ E, (σ ^ p) a = a) → (∀ i < p, DpB v (E ⊓ σ.eigenspace (ζ ^ i)) (A - i) r) → (∀ a ∈ E, θ a ∈ E ∧ v (θ a - A a) ≤ γ * v (A a)) →
    ∀ a ∈ E, v (∑ n ∈ range N, ((ζ - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval θ a - σ a) ≤ ε * v a := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  have r0 := (norm_nonneg _).trans rp
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos e0 p0) r1
  refine (eventually_ge_atTop (p + p * M)).mono fun N l => ?_
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ n ∈ range N, C ((ζ - 1) ^ n / n.factorial) * descPochhammer (Qb p) n := ⟨_, rfl⟩
  obtain ⟨K, K0, hK⟩ := dp_pert hv hc p p0.le g
  refine ⟨min 1 (ε / (p * K + 1)), by positivity, min_le_left _ _, fun E A θ σ h h1 h2 h3 a m => ?_⟩
  set γ := min 1 (ε / (p * K + 1))
  have g0 : 0 ≤ γ := by positivity
  have g1 : γ ≤ 1 := min_le_left _ _
  have g2 : γ * p * K ≤ ε := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (ε / (p * K + 1)))
    nlinarith
  have a1 : DpB v E A p := by
    simpa using dp_dec hv hc z h h1 zero_le_one (A := A) fun i l => by simpa using dp_root hv hc (h2 i l) r1.le rp 0 X (by simp)
  have a2 : DpB v E (θ - A) (γ * p) := fun x m => ⟨sub_mem (h3 x m).1 (a1 x m).1, (h3 x m).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (a1 x m).2 g0)⟩
  have a3 : DpB v E θ p := by simpa using dp_add hv (dp_mono a2 (mul_le_of_le_one_left p0.le g1)) a1
  have a4 : DpB v E (aeval A g - σ) (p * r ^ M) := dp_dec hv hc z h h1 (by positivity) fun i l x m => by
    have := dp_eig hv hc z (h2 i l) r1.le rp M N (by omega) x m
    rw [← hg] at this
    rw [LinearMap.sub_apply, Module.End.mem_eigenspace_iff.1 m.2]
    exact this
  have := (dp_add hv (dp_mono (hK E θ A _ (by positivity) a3 a1 a2).2 g2) (dp_mono a4 ((lt_div_iff₀' p0).1 hM).le) a m).2
  rw [dp_ser, ← hg]
  simpa using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
