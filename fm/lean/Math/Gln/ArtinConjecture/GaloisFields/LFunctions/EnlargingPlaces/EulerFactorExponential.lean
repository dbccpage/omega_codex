import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.goodEnlarge
open ArtinGalois.Pair

def pr (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z * ·)

theorem card_pairProducts (a b : Multiset ℂ) : (pr a b).card = a.card * b.card := by
  simp [pr, Multiset.card_bind]

theorem powerSum_pairProducts (a b : Multiset ℂ) (m : ℕ) : ps (pr a b) m = ps a m * ps b m := by
  induction a using Multiset.induction_on with
  | empty => simp [pr, ps]
  | cons z a ih =>
    have : pr (z ::ₘ a) b = b.map (z * ·) + pr a b := by simp [pr]
    rw [this]
    simp only [ps, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons, add_mul] at ih ⊢
    rw [ih, Multiset.map_map]
    simp [Function.comp_def, mul_pow, Multiset.sum_map_mul_left]

theorem norm_le_of_mem_pairProducts {a b : Multiset ℂ} {r : ℝ} (ha : ∀ z ∈ a, ‖z‖ = 1) (hb : ∀ z ∈ b, ‖z‖ ≤ r) :
    ∀ z ∈ pr a b, ‖z‖ ≤ r := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, ha x hx, one_mul]
  exact hb y hy

theorem norm_ps_le {a : Multiset ℂ} {r : ℝ} (h : ∀ z ∈ a, ‖z‖ ≤ r) (m : ℕ) :
    ‖ps a m‖ ≤ a.card * r ^ m := by
  induction a using Multiset.induction_on with
  | empty => simp [ps]
  | cons z a ih =>
    have h1 := h z (Multiset.mem_cons_self _ _)
    have h2 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    simp only [ps, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h2 ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    have := pow_le_pow_left₀ (norm_nonneg z) h1 m
    push_cast
    linarith

theorem log_hasSum {w : ℂ} (h : ‖w‖ < 1) :
    HasSum (fun m : ℕ => w ^ (m + 1) / (m + 1)) (-Complex.log (1 - w)) := by
  have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log h)
  simpa using this

theorem ps_hasSum {a : Multiset ℂ} (x : ℂ) (h : ∀ c ∈ a, ‖c * x‖ < 1) :
    HasSum (fun m : ℕ => ps a (m + 1) * x ^ (m + 1) / (m + 1)) (-(a.map fun c => Complex.log (1 - c * x)).sum) := by
  induction a using Multiset.induction_on with
  | empty => simp [ps, hasSum_zero]
  | cons z a ih =>
    have h2 := (log_hasSum (h z (Multiset.mem_cons_self _ _))).add (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons, Multiset.sum_cons, neg_add]
    refine h2.congr_fun fun m => ?_
    simp [ps, mul_pow, add_mul, add_div]

theorem exp_neg_tsum {a : Multiset ℂ} (x : ℂ) (h : ∀ c ∈ a, ‖c * x‖ < 1) :
    Complex.exp (-∑' m : ℕ, ps a (m + 1) * x ^ (m + 1) / (m + 1)) = (a.map fun c => 1 - c * x).prod := by
  rw [(ps_hasSum x h).tsum_eq, neg_neg, Complex.exp_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun c hc => ?_)
  rw [Function.comp_apply, Complex.exp_log]
  intro e
  have := h c hc
  rw [← sub_eq_zero.1 e, norm_one] at this
  exact lt_irrefl _ this

theorem prod_norm_le {a : Multiset ℂ} (x : ℂ) {R : ℝ} (h : ∀ c ∈ a, ‖1 - c * x‖ ≤ R) :
    ‖(a.map fun c => 1 - c * x).prod‖ ≤ R ^ a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    have h1 := h z (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul h1 (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) ((norm_nonneg _).trans h1)

variable {F : Type} [Field F] [NumberField F]

theorem two_le_q (v : RamanujanSelberg.Pl F) : (2 : ℝ) ≤ RamanujanSelberg.q v := by
  show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
  exact_mod_cast DirichletSeriesPositivity.two_le_norm F v

theorem q_pos (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := lt_of_lt_of_le two_pos (two_le_q v)

theorem q_ne (v : RamanujanSelberg.Pl F) : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (q_pos v).ne'

theorem summable_q_rpow_neg {c : ℝ} (hc : 1 < c) : Summable fun v : RamanujanSelberg.Pl F => RamanujanSelberg.q v ^ (-c) :=
  (DirichletSeriesPositivity.ideal_summable F hc).comp_injective (i := fun v : RamanujanSelberg.Pl F => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h

theorem norm_q_cpow (v : RamanujanSelberg.Pl F) (s : ℂ) : ‖((RamanujanSelberg.q v : ℝ) : ℂ) ^ s‖ = RamanujanSelberg.q v ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (q_pos v) s

theorem summable_double {S : Set (RamanujanSelberg.Pl F)} (f : {w : RamanujanSelberg.Pl F // w ∉ S} × ℕ → ℂ) (D : ℝ) {σ : ℝ} (hσ : 1 < σ)
    (hD : 0 ≤ D) (h : ∀ p, ‖f p‖ ≤ D * (RamanujanSelberg.q p.1.1 ^ (-σ)) ^ (p.2 + 1)) : Summable f := by
  have h1 : Summable fun w : {w : RamanujanSelberg.Pl F // w ∉ S} => D * RamanujanSelberg.q w.1 ^ (-σ) :=
    ((summable_q_rpow_neg hσ).comp_injective Subtype.val_injective).mul_left D
  have hr : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-σ) := Real.rpow_nonneg two_pos.le _
  have h2 := summable_geometric_of_lt_one hr0 hr
  refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun w => mul_nonneg hD (Real.rpow_nonneg (q_pos _).le _))
    fun m => pow_nonneg hr0 m) fun p => (h p).trans ?_
  have hq : RamanujanSelberg.q p.1.1 ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos two_pos (two_le_q _) (by linarith)
  have h0 : 0 ≤ RamanujanSelberg.q p.1.1 ^ (-σ) := Real.rpow_nonneg (q_pos _).le _
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hq _) (mul_nonneg hD h0)

end ArtinGaloisProofs.goodEnlarge
