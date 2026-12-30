import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.QuotientNorm
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}
  {P : Per U r} {t a b δ l : ℝ} {u v w y ξ : P.B} {x z : T} {j : ℕ}
namespace Per
open Set
variable {c d : ℤ → T} {i k : ℤ}

variable (P) in
def mon (i : ℤ) (x : T) : P.B := U.π ^ i • P.tm x
variable (P) in
def lin (x : T) : P.B := P.mon 1 1 - P.mon 0 x

@[simp] theorem mon_zero : P.mon i 0 = 0 := by simp [mon]
theorem zero_mon : P.mon 0 x = P.tm x := by simp [mon]
theorem mon_mul : P.mon i x * P.mon k z = P.mon (i + k) (x * z) := by rw [mon, mon, mon, zpow_add₀ U.ne, map_mul, smul_mul_smul_comm]
theorem N_mon : P.N t (P.mon i x) = ‖U.π‖ ^ i * P.N t (P.tm x) := by rw [mon, N_smul, norm_zpow]
theorem isUnit_mon (h : x ≠ 0) : IsUnit (P.mon i x) := mon_unit (smul_ne_zero (zpow_ne_zero _ U.ne) (isUnit_teichmuller h).ne_zero)
theorem gaussNorm_teichmuller_zpow : P.N t (P.tm (x ^ i)) = P.N t (P.tm x) ^ i := map_zpow₀ ((P.N t).toMonoidWithZeroHom.comp P.tm) x i
theorem gaussNorm_teichmuller_eq_rpow (t a : ℝ) (x : T) : P.N t (P.tm x) = P.N a (P.tm x) ^ Real.exp (t - a) := by
  rw [P.NormTeichmuller, P.NormTeichmuller, ← Real.rpow_mul (norm_nonneg _), ← Real.exp_add, add_sub_cancel]

theorem continuousOn_N (w : P.B) : ContinuousOn (P.N · w) (Icc a b) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun V hV => ?_
  obtain ⟨ε, hε, le⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hV
  obtain ⟨s, c, h⟩ := P.dense w a b ε hε
  refine ⟨_, Continuous.continuousOn ?_, fun t ht => le (((P.N t).abs_abv_sub_le_abv_sub _ _).trans (h t ht))⟩
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa using continuous_const
  refine (Continuous.finset_sup'_apply ne (f := fun i t => P.N t (U.π ^ i • P.tm (c i))) fun i _ => ?_).congr fun t =>
    (Finset.sup'_le _ _ (P.orth t s c)).antisymm (gaussNorm_sum_le₂ (Finset.le_sup'_of_le _ ne.choose_spec (by simp)) fun i hi => Finset.le_sup'_of_le _ hi le_rfl)
  simp only [N_smul, P.NormTeichmuller]
  exact continuous_const.mul (continuous_const.rpow Real.continuous_exp fun t => .inr (Real.exp_pos t))

structure IsTeichmullerDigits (t δ : ℝ) (w : P.B) (c : ℤ → T) : Prop where
  le : ∀ i, P.N t (P.mon i (c i)) ≤ δ
  sum : ∀ᶠ s : Finset ℤ in atTop, P.N t (w - ∑ i ∈ s, P.mon i (c i)) ≤ ‖U.π‖ * δ

theorem exists_isTeichmullerDigits (w : P.B) (a b : ℝ) : ∃ (s : Finset ℤ) (c : ℤ → T), (∀ i ∉ s, c i = 0) ∧
    ∀ t ∈ Icc a b, IsTeichmullerDigits t (P.N t w) w c ∧ Sim t ‖U.π‖ (∑ i ∈ s, P.mon i (c i)) w := by
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨∅, 0, by simp, fun t _ => ⟨⟨by simp, by simp⟩, by simp [Sim]⟩⟩
  obtain ⟨ε, hε, le⟩ := (isCompact_Icc (a := a) (b := b)).exists_forall_le' (continuousOn_N w) fun t _ => (P.N t).pos w0
  obtain ⟨s, c, h⟩ := P.dense w a b _ (mul_pos (pi_pos U) hε)
  refine ⟨s, fun i => if i ∈ s then c i else 0, fun i h => if_neg h, fun t ht => ?_⟩
  have S : Sim t ‖U.π‖ (∑ i ∈ s, P.mon i (c i)) w := gaussNorm_sub_le_symm ((h t ht).trans (by gcongr; exact le t ht))
  refine ⟨⟨fun i => ?_, (eventually_ge_atTop s).mono fun s' h => ?_⟩, by simpa [apply_ite (P.mon _)]⟩
  · split_ifs with hi
    exacts [(P.orth t s c i hi).trans (S.eq U.lt).le, by simp]
  · simpa [apply_ite (P.mon _), Finset.inter_eq_right.2 h] using gaussNorm_sub_le_symm S

theorem isTeichmullerDigits_one : IsTeichmullerDigits t 1 (1 : P.B) fun i => if i = 0 then 1 else 0 :=
  ⟨fun i => by split_ifs <;> simp [*, zero_mon], (eventually_ge_atTop {0}).mono fun s h => by
    simp [apply_ite (P.mon _), Finset.singleton_subset_iff.1 h, zero_mon]⟩

namespace IsTeichmullerDigits
theorem mono (h : IsTeichmullerDigits t a w c) (e : a ≤ δ) : IsTeichmullerDigits t δ w c := ⟨fun i => (h.le i).trans e, h.sum.mono fun _ h => h.trans (by gcongr)⟩

theorem sub (h : IsTeichmullerDigits t δ u c) (k : IsTeichmullerDigits t δ v d) : IsTeichmullerDigits t δ (u - v) fun i => c i - d i := by
  have h0 : 0 ≤ δ := le_trans (by simp) (h.le 0)
  have e i := norm_smul_teichmuller_sub_sub_le (h.le i) (k.le i)
  exact ⟨fun i => nle ((e i).trans (mul_le_of_le_one_left h0 U.lt.le)) (gaussNorm_sub_le (h.le i) (k.le i)), (h.sum.and k.sum).mono fun s h =>
    gaussNorm_le_of_eq (gaussNorm_sub_le (gaussNorm_sub_le h.1 h.2) (gaussNorm_sum_le₂ (s := s) (by positivity) fun i _ => e i)) (by simp only [Finset.sum_sub_distrib, mon]; ring)⟩

theorem mul (h : IsTeichmullerDigits t δ w c) (k x) : IsTeichmullerDigits t (P.N t (P.mon k x) * δ) (P.mon k x * w) fun i => x * c (i - k) := by
  have e i : P.mon i (x * c (i - k)) = P.mon k x * P.mon (i - k) (c (i - k)) := by rw [mon_mul, add_sub_cancel]
  refine ⟨fun i => by rw [e, map_mul]; exact mul_le_mul_of_nonneg_left (h.le _) (by simp),
    ((tendsto_finset_image_atTop_atTop (i := (· + k)) (j := (· - k)) fun i => by simp).eventually h.sum).mono fun s h => ?_⟩
  rw [Finset.sum_image sub_left_injective.injOn] at h
  simp only [e, ← Finset.mul_sum, ← mul_sub, map_mul]
  rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h (by simp)

theorem orth (h : IsTeichmullerDigits t δ w c) (i) : P.N t (P.mon i (c i)) ≤ max (‖U.π‖ * δ) (P.N t w) :=
  let ⟨s, e, m⟩ := (h.sum.and (eventually_ge_atTop {i})).exists
  (P.orth t s c i (Finset.singleton_subset_iff.1 m)).trans (nle (gaussNorm_sub_le_symm (le_max_of_le_left e)) (le_max_right _ _))

theorem dominant (h : IsTeichmullerDigits t (P.N t w) w c) : ∃ i, P.N t (P.mon i (c i)) = P.N t w := by
  by_contra! k
  have k i := (h.le i).lt_of_ne (k i)
  have h0 := lt_of_le_of_lt ((P.N t).nonneg _) (k 0)
  obtain ⟨s, e⟩ := h.sum.exists
  simpa using gaussNorm_add_lt (e.trans_lt (mul_lt_of_lt_one_left h0 U.lt)) (nsum' (s := s) h0 fun i _ => k i)

theorem unique (h : IsTeichmullerDigits t δ w c) (k : IsTeichmullerDigits t δ w d) (i) : P.N t (P.mon i (c i) - P.mon i (d i)) ≤ ‖U.π‖ * δ :=
  have e := norm_smul_teichmuller_sub_sub_le (h.le i) (k.le i)
  nle (gaussNorm_sub_le_symm e) (((h.sub k).orth i).trans (max_le le_rfl (le_trans (by simp) e)))

theorem sim (h : IsTeichmullerDigits t (P.N t u) u c) (k : IsTeichmullerDigits t (P.N t v) v c) : Sim t ‖U.π‖ u v := by
  obtain ⟨i, e⟩ := h.dominant
  simpa [Sim] using ((h.mono (e.ge.trans (k.le i))).sub k).sum.exists

theorem mul_lin (h : IsTeichmullerDigits t δ w c) (x) : IsTeichmullerDigits t (max ‖U.π‖ (P.N t (P.tm x)) * δ) (P.lin x * w) fun i => c (i - 1) - x * c i := by
  have h0 : 0 ≤ δ := le_trans (by simp) (h.le 0)
  simpa [lin, sub_mul] using ((h.mul 1 1).mono (δ := max ‖U.π‖ (P.N t (P.tm x)) * δ) (by gcongr; simp [N_mon])).sub
    ((h.mul 0 x).mono (by gcongr; simp [N_mon]))
end IsTeichmullerDigits

theorem N_lin : P.N t (P.lin x) = max ‖U.π‖ (P.N t (P.tm x)) := by
  refine le_antisymm (gaussNorm_sub_le (by simp [N_mon]) (by simp [N_mon])) (le_of_not_gt fun k => ?_)
  have h := (isTeichmullerDigits_one (P := P) (t := t)).mul_lin x
  rw [mul_one, mul_one] at h
  have h i := (h.orth i).trans_lt (max_lt (mul_lt_of_lt_one_left (lt_max_of_lt_left (pi_pos U)) U.lt) k)
  exact (max_lt (h 1) (h 0)).ne (by simp [N_mon, P.NormTeichmuller])

theorem lin_ne : P.lin x ≠ 0 := (P.N 0).pos_iff.1 (by rw [N_lin]; exact lt_max_of_lt_left (pi_pos U))

theorem uniform (h : ∀ t ∈ Icc a b, P.N t (u - v) < P.N t v) : ∃ l < 1, ∀ t ∈ Icc a b, Sim t l u v := by
  have pos t ht := lt_of_le_of_lt ((P.N t).nonneg _) (h t ht)
  obtain ⟨l, l1, k⟩ := isCompact_Icc.exists_forall_le' ((continuousOn_N (u - v)).div (continuousOn_N v) fun t ht => (pos t ht).ne').neg
    fun t ht => neg_lt_neg ((div_lt_one (pos t ht)).2 (h t ht))
  exact ⟨-l, neg_lt.1 l1, fun t ht => (div_le_iff₀ (pos t ht)).1 (le_neg.1 (k t ht))⟩

open Polynomial in
theorem induction [IsAlgClosed T] (a b : ℝ) (R : P.B → Prop) (hm : ∀ k x, R (P.mon k x))
    (hl : ∀ x, ∀ t ∈ Icc a b, P.N t (P.tm x) = ‖U.π‖ → R (P.lin x)) (mul : ∀ {u v}, R u → R v → R (u * v))
    (sim : ∀ {u v}, (∃ l < 1, ∀ t ∈ Icc a b, Sim t l u v) → R v → R u) (w) : R w := by
  have hl x : R (P.lin x) := by
    by_cases! h : ∀ t ∈ Icc a b, P.N t (P.tm x) < ‖U.π‖
    · exact sim (uniform fun t ht => by simpa [lin, N_mon] using h t ht) (hm 1 1)
    by_cases! k : ∀ t ∈ Icc a b, ‖U.π‖ < P.N t (P.tm x)
    · refine sim (v := -P.mon 0 x) (uniform fun t ht => by simpa [lin, N_mon] using k t ht) (sim ⟨_, U.lt, fun t _ => ?_⟩ (hm 0 (-x)))
      simpa [Sim, zero_mon, P.NormTeichmuller] using P.teichmullerAdd t x (-x)
    obtain ⟨⟨t, ht, h⟩, t', ht', k⟩ := And.intro h k
    obtain ⟨t, ht, e⟩ := isPreconnected_Icc.intermediate_value ht' ht (continuousOn_N (P.tm x)) ⟨k, h⟩
    exact hl x t ht e
  have key (S : Multiset T) : ∃ m, R m ∧ ∀ t, IsTeichmullerDigits t (P.N t m) m fun i => if i < 0 then 0 else coeff (S.map (X - Polynomial.C ·)).prod i.toNat := by
    induction S using Multiset.induction with
    | empty =>
      refine ⟨1, by simpa [zero_mon] using hm 0 1, fun t => ?_⟩
      rw [map_one]; refine (congrArg _ (funext fun i => ?_)).mp isTeichmullerDigits_one
      rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> first | rfl | omega
    | cons x S ih =>
      obtain ⟨m, h, k⟩ := ih
      refine ⟨_, mul (hl x) h, fun t => ?_⟩
      rw [map_mul, N_lin]; refine (congrArg _ (funext fun i => ?_)).mp ((k t).mul_lin x)
      obtain h | rfl | h := lt_trichotomy i 0
      · rw [if_pos (by omega)]; simp [h]
      · simp
      · rw [if_neg (by omega), show i.toNat = (i - 1).toNat + 1 by omega]; simp [h.not_gt, sub_mul]
  obtain ⟨s, c, c0, h⟩ := exists_isTeichmullerDigits w a b
  obtain ⟨k, hk⟩ := s.bddBelow
  obtain ⟨x, S, e⟩ : ∃ (x : T) (S : Multiset T), ∑ i ∈ s, monomial (i - k).toNat (c i) = Polynomial.C x * (S.map (X - Polynomial.C ·)).prod :=
    ⟨_, _, (IsAlgClosed.splits _).eq_prod_roots⟩
  obtain ⟨m, Rm, D⟩ := key S
  refine sim ⟨_, U.lt, fun t ht => (h t ht).1.sim ?_⟩ (mul (hm k x) Rm)
  rw [map_mul]; refine (congrArg _ (funext fun i => ?_)).mp ((D t).mul k x)
  split_ifs with l
  · rw [mul_zero, c0 i fun m => by have := hk m; omega]
  · rw [← coeff_C_mul, ← e, finset_sum_coeff, Finset.sum_eq_single i (fun j m _ => coeff_monomial_of_ne _ (by have := hk m; omega))
      fun m => by simp [c0 i m], coeff_monomial_same]

section
variable (h : P.N t (P.tm x) = ‖U.π‖)
include h

theorem break_ne : x ≠ 0 := fun e => (pi_pos U).ne (by simpa [e] using h)
theorem N_break : P.N t (P.mon i z) = P.N t (P.tm (x ^ i * z)) := by rw [N_mon, map_mul, map_mul, gaussNorm_teichmuller_zpow, h]

theorem lin_dvd (i z) : P.lin x ∣ P.mon i z - P.tm (x ^ i * z) := by
  have e (i : ℤ) z : P.mon (i + 1) z - P.tm (x ^ (i + 1) * z) = P.lin x * P.mon i z + (P.mon i (x * z) - P.tm (x ^ i * (x * z))) := by
    rw [zpow_add_one₀ (break_ne h)]; simp [lin, sub_mul, mon_mul, add_comm, mul_assoc]
  induction i generalizing z with
  | zero => simp [zero_mon]
  | succ i ih => rw [e]; exact dvd_add (by simp) (ih _)
  | pred i ih =>
    have := ih (x⁻¹ * z)
    rwa [← sub_add_cancel (-i : ℤ) 1, e, dvd_add_right (by simp), mul_inv_cancel_left₀ (break_ne h)] at this

theorem Q_ser {I : Type} {s : Finset I} {n : I → ℤ} {c : I → T} (h0 : 0 ≤ δ) (le : ∀ i ∈ s, P.N t (P.mon (n i) (c i)) ≤ δ) :
    Q t (P.lin x) (∑ i ∈ s, P.mon (n i) (c i) - P.tm (∑ i ∈ s, x ^ n i * c i)) ≤ ‖U.π‖ * δ :=
  quotientNorm_le_of_dvd_sub (Q_le_N.trans (gaussNorm_sub_le_symm (gaussNorm_teichmuller_sum_sub_le h0 fun i hi => (N_break h).ge.trans (le i hi)))) (by
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun i _ => lin_dvd h _ _)

theorem gen_lin : Gen t ‖U.π‖ (P.lin x) := by
  refine ⟨le_rfl, U.lt, (Q_le_N.trans_eq (map_one _)).eq_of_not_lt fun k => ?_, fun w => ?_⟩
  · obtain ⟨g, k⟩ := Q_lt.1 k
    obtain ⟨s, c, c0, D⟩ := exists_isTeichmullerDigits g t t
    have D := (D t (by simp)).1.mul_lin x
    rw [← N_lin, ← map_mul, neq (v := 1) (by rwa [map_one, AbsoluteValue.map_sub]), map_one] at D
    have S := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := s) (f := fun i => x ^ (i + 1) * c i) fun i hi => by simp [c0 i hi]
    have S := (hasSum_ite_eq (0 : ℤ) (1 : T)).sub (((Equiv.subRight (1 : ℤ)).hasSum_iff.2 S).sub S)
    let G := IsUltrametricDist.ball_openAddSubgroup T one_pos
    refine absurd (mem_ball_zero_iff.1 (G.isClosed.mem_of_tendsto S (.of_forall fun s => G.sum_mem fun i _ => mem_ball_zero_iff.2 ?_))) (by simp)
    have := ((isTeichmullerDigits_one.sub D).orth i).trans_lt (max_lt (by simpa using U.lt) k)
    rw [N_break h, P.NormTeichmuller, Real.rpow_lt_one_iff' (norm_nonneg _) (Real.exp_pos t)] at this
    refine lt_of_eq_of_lt (congrArg norm ?_) this
    by_cases e : i = 0 <;> simp [e, mul_sub, zpow_add_one₀ (break_ne h) i, mul_assoc]
  · obtain ⟨s, c, -, D⟩ := exists_isTeichmullerDigits w t t
    obtain ⟨D, S⟩ := D t (by simp)
    exact ⟨_, quotientNorm_sub_le_trans (Q_le_N.trans (gaussNorm_sub_le_symm S)) (Q_ser h (by simp) fun i _ => D.le i)⟩

theorem div_lin (ht : t ∈ Icc a b) (l0 : ‖U.π‖ ≤ l) (l1 : l < 1) (hw : Q t (P.lin x) w ≤ l * P.N t w) :
    ∃ g, ∀ t' ∈ Icc a b, Sim t' (max ‖U.π‖ (l ^ Real.exp (a - t))) (P.lin x * g) w := by
  have pos := (pi_pos U).trans_le l0
  obtain ⟨s, c, -, D⟩ := exists_isTeichmullerDigits w a b
  obtain ⟨k, hk⟩ := (D t ht).1.dominant
  obtain ⟨d, hd⟩ : ∃ d : ℤ → T, ∀ i, x ^ k * d i = x ^ i * c i := ⟨_, fun i => mul_div_cancel₀ _ (zpow_ne_zero _ (break_ne h))⟩
  have pk := zpow_pos (pi_pos U) k
  have le i : ‖d i‖ ≤ ‖c k‖ := (gaussNorm_teichmuller_le_iff (P := P) (t := t)).1 (le_of_mul_le_mul_left (by
    rw [← N_mon, ← N_mon, hk, N_break h, hd, ← N_break h]; exact (D t ht).1.le i) pk)
  obtain ⟨g, e⟩ := Finset.dvd_sum (s := s) fun i _ => dvd_sub (lin_dvd h i (c i)) (lin_dvd h k (d i))
  simp only [hd, sub_sub_sub_cancel_right, Finset.sum_sub_distrib] at e
  obtain ⟨z, R⟩ : ∃ z, ∀ t ∈ Icc a b, P.N t (w - P.lin x * g - P.mon k z) ≤ ‖U.π‖ * P.N t w := ⟨∑ i ∈ s, d i, fun t ht => by
    refine ntr (v := ∑ i ∈ s, P.mon k (d i)) (gaussNorm_le_of_eq (gaussNorm_sub_le_symm (D t ht).2) (by rw [← e]; ring)) (gaussNorm_sub_le_symm ?_)
    simp only [mon, ← Finset.smul_sum, ← smul_sub, N_smul, norm_zpow]
    grw [gaussNorm_teichmuller_sum_sub_le ((P.N t).nonneg _) fun i _ => gaussNorm_teichmuller_le_iff.2 (le i), mul_left_comm, ← N_mon, (D t ht).1.le k]⟩
  have := qle (quotientNorm_sub_le_symm (quotientNorm_le_of_dvd_sub (v := w - P.mon k z) (ξ := P.lin x) (Q_le_N.trans ((R t ht).trans
    (mul_le_mul_of_nonneg_right l0 (by simp)))) ⟨g, by ring⟩)) hw
  have := quotientNorm_le_of_dvd_sub this (dvd_sub_comm.1 (lin_dvd h k z))
  rw [quotientNorm_teichmuller (gen_lin h).one, ← N_break h, ← hk, N_mon, N_mon, mul_left_comm] at this
  have := le_of_mul_le_mul_left this pk
  refine ⟨g, fun t' ht' => gaussNorm_sub_le_symm ?_⟩
  rw [max_mul_of_nonneg _ _ (by simp)]
  refine nle (le_max_of_le_left (R t' ht')) (le_max_of_le_right ?_)
  grw [N_mon, gaussNorm_teichmuller_eq_rpow t' t z, Real.rpow_le_rpow (by simp) this (Real.exp_pos _).le, Real.mul_rpow pos.le (by simp), ← gaussNorm_teichmuller_eq_rpow,
    mul_left_comm, ← N_mon, (D t' ht').1.le k]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge pos l1.le (by simp [ht'.1])) (by simp)
end

variable [IsAlgClosed T]

theorem div_near (a b : ℝ) (y : P.B) : ∀ l < 1, ∃ l' < 1, ∀ w, (∀ t ∈ Icc a b, ∃ g, Sim t l (y * g) w) →
    ∃ g, ∀ t ∈ Icc a b, Sim t l' (y * g) w := by
  have tr {t l l' : ℝ} {u v w : P.B} (a : l < 1) (b : l' < 1) (h : Sim t l u v) (k : Sim t l' v w) :=
    (h.mono (le_max_left l l')).trans (k.mono (le_max_right _ _)) (max_lt a b)
  have mr {t l : ℝ} {u v : P.B} (h : Sim t l u v) g : Sim t l (u * g) (v * g) := by simpa only [mul_comm g] using h.mul_left g
  revert y
  refine induction a b _ (fun k x l l1 => ?_) (fun x t ht h l l1 => ?_) (fun {u v} hu hv l l1 => ?_) fun {u v} ⟨m, m1, s⟩ hv l l1 => ?_
  · obtain rfl | x0 := eq_or_ne x 0
    · exact ⟨l, l1, by simp⟩
    · exact ⟨0, one_pos, fun w _ => ((isUnit_mon (i := k) x0).dvd (a := w)).imp fun g e t _ => by rw [← e]; exact .refl le_rfl w⟩
  · refine ⟨_, max_lt U.lt (Real.rpow_lt_one (by positivity) (max_lt U.lt l1) (Real.exp_pos (a - t))), fun w hw => ?_⟩
    obtain ⟨g, s⟩ := hw t ht
    exact div_lin h ht (le_max_left _ l) (max_lt U.lt l1) ((Q_le g).trans (gaussNorm_sub_le_symm (s.mono (le_max_right _ _))))
  · obtain rfl | u0 := eq_or_ne u 0
    · exact ⟨l, l1, by simp⟩
    obtain ⟨m, m1, hu⟩ := hu l l1
    obtain ⟨n, n1, hv⟩ := hv _ (max_lt l1 m1)
    simp only [mul_assoc]
    refine ⟨_, max_lt n1 m1, fun w hw => ?_⟩
    obtain ⟨f, hf⟩ := hu w fun t ht => ⟨_, (hw t ht).choose_spec⟩
    refine (hv f fun t ht => (hw t ht).imp fun g s => ?_).imp fun g hg t ht => tr n1 m1 ((hg t ht).mul_left u) (hf t ht)
    have := tr l1 m1 s ((hf t ht).symm m1)
    rw [Sim, ← mul_sub, map_mul, map_mul, mul_left_comm] at this
    exact le_of_mul_le_mul_left this (by simpa)
  · obtain ⟨n, n1, hv⟩ := hv _ (max_lt m1 l1)
    exact ⟨_, max_lt m1 n1, fun w hw => (hv w fun t ht => (hw t ht).imp fun g => tr m1 l1 (mr ((s t ht).symm m1) g)).imp
      fun g hg t ht => tr m1 n1 (mr (s t ht) g) (hg t ht)⟩

theorem dvd_of_Q (y0 : y ≠ 0) (h : ∀ t, Q t y w = 0) : y ∣ w := by
  by_contra ne
  have key (a b ε : ℝ) (hε : 0 < ε) : ∃ g, ∀ t ∈ Icc a b, P.N t (w - y * g) ≤ ε * P.N t w := by
    obtain ⟨l, l1, k⟩ := div_near a b y _ one_half_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (max_lt l1 one_pos)
    refine Exists.imp (fun g (h : ∀ t ∈ Icc a b, P.N t (w - y * g) ≤ max l 0 ^ n * P.N t w) t ht =>
      (h t ht).trans (mul_le_mul_of_nonneg_right hn.le (by simp))) ?_
    clear hn
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg⟩ := k (w - y * f) fun t _ => (Q_lt.1 ((quotientNorm_le_of_dvd_sub (v := w - y * f) (h t).le (by simp)).trans_lt
        (mul_pos one_half_pos ((P.N t).pos fun e => ne ⟨f, sub_eq_zero.1 e⟩)))).imp fun g e => gaussNorm_sub_le_symm e.le
      exact ⟨f + g, fun t ht => by grw [mul_add, ← sub_sub, gaussNorm_sub_le_symm ((hg t ht).mono (le_max_left l 0)), hf t ht, pow_succ', mul_assoc]⟩
  choose g hg using fun n : ℕ => key (-n) n (1 / (n + 1)) (by positivity)
  have lim t : Tendsto (fun n => P.N t (w - y * g n)) atTop (𝓝 0) :=
    squeeze_zero' (by simp) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|).mono fun n h => hg n t (abs_le.1 h))
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (P.N t w))
  obtain ⟨f, hf⟩ := P.complete g fun t => by
    have := ((lim t).max ((tendsto_add_atTop_iff_nat 1).2 (lim t))).div_const (P.N t y)
    rw [max_self, zero_div] at this
    refine squeeze_zero (by simp) (fun n => ?_) this
    rw [le_div_iff₀ (by simpa), ← map_mul]; exact gaussNorm_le_of_eq (gaussNorm_sub_le (le_max_left _ _) (le_max_right _ _)) (by ring)
  refine ne ⟨f, sub_eq_zero.1 ?_⟩
  simpa using ge_of_tendsto' (b := P.N 0 (w - y * f)) ((lim 0).max ((hf 0).const_mul (P.N 0 y))) fun n => by
    rw [← map_mul]; exact gaussNorm_le_of_eq (gaussNorm_sub_le (le_max_left _ _) (le_max_right _ _)) (by ring)

theorem break_or_mon (a b : ℝ) (w : P.B) : (∃ t ∈ Icc a b, ∃ x g, P.N t (P.tm x) = ‖U.π‖ ∧ ∃ l < 1, Sim t l w (P.lin x * g)) ∨
    ∃ k x, ∀ t ∈ Icc a b, P.N t w = P.N t (P.mon k x) := by
  revert w
  refine induction a b _ (fun k x => .inr ⟨k, x, fun _ _ => rfl⟩) (fun x t ht h => .inl ⟨t, ht, x, 1, h, 0, by simp [Sim]⟩) ?_ ?_
  · rintro u v (⟨t, ht, x, g, h, l, l1, s⟩ | ⟨k, x, e⟩)
    · exact fun _ => .inl ⟨t, ht, x, v * g, h, l, l1, by rw [mul_comm u, mul_left_comm]; exact s.mul_left v⟩
    rintro (⟨t, ht, x, g, h, l, l1, s⟩ | ⟨k', x', e'⟩)
    · exact .inl ⟨t, ht, x, u * g, h, l, l1, by rw [mul_left_comm]; exact s.mul_left u⟩
    · exact .inr ⟨k + k', x * x', fun t ht => by rw [← mon_mul, map_mul, map_mul, e t ht, e' t ht]⟩
  · rintro u v ⟨m, m1, S⟩ (⟨t, ht, x, g, h, l, l1, s⟩ | ⟨k, x, e⟩)
    · exact .inl ⟨t, ht, x, g, h, _, max_lt m1 l1, ((S t ht).mono (le_max_left _ _)).trans (s.mono (le_max_right _ _)) (max_lt m1 l1)⟩
    · exact .inr ⟨k, x, fun t ht => ((S t ht).eq m1).trans (e t ht)⟩

end Per
end ArtinSoluble.L.BerkovichSpaces.Far
