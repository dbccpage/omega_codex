import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.KummerStatements

namespace PadicSections
namespace Y

open PadicSections.B

section S7PKC
variable {q : ℕ} [Fact q.Prime]

private lemma norm_prime_padicComplex₃ : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by
  have h : (q : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (q : ℚ_[q]) := by simp
  rw [h, norm_algebraMap', Padic.norm_p]

private lemma padicComplex_norm_intCast_le_one (n : ℤ) : ‖(n : ℂ_[q])‖ ≤ 1 := by
  have h : (n : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (n : ℚ_[q]) := by simp
  rw [h, norm_algebraMap']; exact Padic.norm_int_le_one n

private lemma norm_padicInt_toPadicComplex (z : ℤ_[q]) : ‖PadicIntToPadicComplex₇ z‖ = ‖z‖ := by
  show ‖algebraMap ℚ_[q] ℂ_[q] (z : ℚ_[q])‖ = ‖z‖
  rw [norm_algebraMap', PadicInt.norm_def]

private lemma principalUnit_norm_eq_one {a : ℂ_[q]} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have h1 : a = (a - 1) + 1 := by ring
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := (1 : ℂ_[q]))
    (by rw [norm_one]; exact h.ne)
  rw [← h1, norm_one, max_eq_right h.le] at this
  exact this

private lemma principalUnit_mul {a b : ℂ_[q]} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) :
    ‖a * b - 1‖ < 1 := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
  rw [norm_mul, principalUnit_norm_eq_one ha, one_mul]; exact hb

private lemma principalUnit_inv {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have h0 : a ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at ha; exact lt_irrefl _ ha
  have e : a⁻¹ - 1 = a⁻¹ * (1 - a) := by field_simp
  rw [e, norm_mul, norm_inv, principalUnit_norm_eq_one ha, inv_one, one_mul, norm_sub_rev]; exact ha

private lemma principalUnit_pow {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) (k : ℕ) : ‖a ^ k - 1‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact principalUnit_mul ih ha

private lemma principalUnit_zpow {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) (k : ℤ) : ‖a ^ k - 1‖ < 1 := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact principalUnit_pow ha k
  | negSucc k => rw [zpow_negSucc]; exact principalUnit_inv (principalUnit_pow ha _)

private lemma principalUnit_prod {ι : Type} (s : Finset ι) (f : ι → ℂ_[q])
    (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖(∏ i ∈ s, f i) - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact principalUnit_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end S7PKC

section KummerBoundEstimates
variable {q : ℕ} [Fact q.Prime]

private lemma principalUnit_ne_zero {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) : a ≠ 0 := by
  intro h; rw [h, zero_sub, norm_neg, norm_one] at ha; exact lt_irrefl _ ha

private lemma principalUnit_log_one {Lg : ℂ_[q] → ℂ_[q]}
    (hA : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b) : Lg 1 = 0 := by
  have h := hA 1 1 (by simp) (by simp)
  rw [mul_one] at h
  linear_combination -h

private lemma principalUnit_log_pow {Lg : ℂ_[q] → ℂ_[q]}
    (hA : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b)
    {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) (k : ℕ) : Lg (a ^ k) = (k : ℂ_[q]) * Lg a := by
  induction k with
  | zero => simp [principalUnit_log_one hA]
  | succ k ih => rw [pow_succ, hA _ _ (principalUnit_pow ha k) ha, ih]; push_cast; ring

private lemma principalUnit_log_inv {Lg : ℂ_[q] → ℂ_[q]}
    (hA : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b)
    {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) : Lg (a⁻¹) = - Lg a := by
  have h := hA a a⁻¹ ha (principalUnit_inv ha)
  rw [mul_inv_cancel₀ (principalUnit_ne_zero ha), principalUnit_log_one hA] at h
  linear_combination -h

private lemma principalUnit_log_zpow {Lg : ℂ_[q] → ℂ_[q]}
    (hA : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b)
    {a : ℂ_[q]} (ha : ‖a - 1‖ < 1) (k : ℤ) : Lg (a ^ k) = (k : ℂ_[q]) * Lg a := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, principalUnit_log_pow hA ha]; push_cast; ring
  | negSucc k =>
    rw [zpow_negSucc, principalUnit_log_inv hA (principalUnit_pow ha _), principalUnit_log_pow hA ha]
    push_cast; ring

private lemma principalUnit_log_prod {ι : Type} {Lg : ℂ_[q] → ℂ_[q]}
    (hA : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b)
    (s : Finset ι) (f : ι → ℂ_[q]) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) :
    Lg (∏ i ∈ s, f i) = ∑ i ∈ s, Lg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [principalUnit_log_one hA]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hA _ _ (h j (Finset.mem_insert_self _ _))
        (principalUnit_prod s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private lemma ringEquiv_pow_succ_apply₂ (ψ : ℂ_[q] ≃+* ℂ_[q]) (k : ℕ) (z : ℂ_[q]) :
    (ψ ^ (k + 1)) z = ψ ((ψ ^ k) z) := by
  rw [pow_succ']; rfl

private lemma norm_ringEquiv_pow_apply₂ (ψ : ℂ_[q] ≃+* ℂ_[q]) (hψ : ∀ z, ‖ψ z‖ = ‖z‖) (k : ℕ)
    (z : ℂ_[q]) : ‖(ψ ^ k) z‖ = ‖z‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ringEquiv_pow_succ_apply₂, hψ, ih]

private lemma ringEquiv_pow_apply_mem_subfield₂ (ψ : ℂ_[q] ≃+* ℂ_[q]) (K : Subfield ℂ_[q])
    (hψ : ∀ z ∈ K, ψ z ∈ K) (k : ℕ) (z : ℂ_[q]) (hz : z ∈ K) : (ψ ^ k) z ∈ K := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [ringEquiv_pow_succ_apply₂]; exact hψ _ ih

private lemma principalUnit_log_pow_aut_comm (ψ : ℂ_[q] ≃+* ℂ_[q]) (hψ : ∀ z, ‖ψ z‖ = ‖z‖) (Lg : ℂ_[q] → ℂ_[q])
    (hL : ∀ a : ℂ_[q], ‖a - 1‖ < 1 → Lg (ψ a) = ψ (Lg a)) (k : ℕ) (a : ℂ_[q])
    (ha : ‖a - 1‖ < 1) : Lg ((ψ ^ k) a) = (ψ ^ k) (Lg a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : ‖(ψ ^ k) a - 1‖ < 1 := by
      rw [← map_one (ψ ^ k), ← map_sub, norm_ringEquiv_pow_apply₂ ψ hψ]; exact ha
    rw [ringEquiv_pow_succ_apply₂, ringEquiv_pow_succ_apply₂, hL _ h1, ih]

end KummerBoundEstimates

private lemma zpow_pow_comm_field₂ {K : Type} [Field K] (x : K) (k : ℤ) (M : ℕ) : (x ^ k) ^ M = (x ^ M) ^ k := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

private lemma pow_zpow_mul_zpow_neg_eq {K : Type} [Field K] (b a c : K) (n : ℤ) (M0 : ℕ) (h : b ^ M0 = a * c)
    (hc : c ≠ 0) : (b ^ M0) ^ n * c ^ (-n) = a ^ n := by
  rw [h, mul_zpow, zpow_neg, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hc), mul_one]

private lemma norm_padicInt_sub_intCast_le_inv_pow {q : ℕ} [Fact q.Prime] (m : ℕ) (r : ℤ) (rq : ℤ_[q])
    (hr : ((r : ℤ_[q]) - rq) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) :
    ‖PadicIntToPadicComplex₇ rq - (r : ℂ_[q])‖ ≤ ((q : ℝ) ^ m)⁻¹ := by
  have e : PadicIntToPadicComplex₇ rq - (r : ℂ_[q]) = - PadicIntToPadicComplex₇ ((r : ℤ_[q]) - rq) := by
    rw [map_sub, map_intCast]; ring
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hr
  rw [e, norm_neg, norm_padicInt_toPadicComplex, ← hy, norm_mul, PadicInt.norm_p_pow, zpow_neg, zpow_natCast]
  calc ‖y‖ * ((q : ℝ) ^ m)⁻¹ ≤ 1 * ((q : ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one y) (by positivity)
    _ = ((q : ℝ) ^ m)⁻¹ := one_mul _

private lemma norm_sum_intCast_mul_le_zpow {d : ℕ} (q : ℕ) [Fact q.Prime] (m M0 v c0 : ℕ) (c3 : ℤ)
    (hM0 : ‖(M0 : ℂ_[q])‖ = (q : ℝ) ^ (-(v : ℤ))) {D : ℕ} (n : Fin d → ℤ) (x la : Fin d → ℂ_[q])
    (ψ : ℂ_[q] ≃+* ℂ_[q]) (hψn : ∀ z, ‖ψ z‖ = ‖z‖) (r : Fin D → ℤ)
    (rq : Fin D → ℤ_[q]) (hr : ∀ s, ((r s : ℤ_[q]) - rq s) ∈ Ideal.span {(q : ℤ_[q]) ^ m})
    (hx : ∀ i, x i = ∑ s : Fin D, PadicIntToPadicComplex₇ (rq s) * (ψ ^ (s : ℕ)) (la i)) (Y : ℂ_[q])
    (hY : Y = ∑ i, (n i : ℂ_[q]) * ∑ s : Fin D, (r s : ℂ_[q]) * (ψ ^ (s : ℕ)) (la i))
    (L : ℂ_[q]) (hL : ‖L‖ ≤ (q : ℝ) ^ c3)
    (hLY : (q : ℂ_[q]) ^ m * L = (q : ℂ_[q]) ^ c0 * ((M0 : ℂ_[q]) * Y))
    (hla : ∀ i, ‖(M0 : ℂ_[q]) * la i‖ ≤ (q : ℝ) ^ c3) :
    ‖∑ i, (n i : ℂ_[q]) * x i‖ ≤ (q : ℝ) ^ (-((m : ℤ) - ((c0 : ℤ) + c3 + v))) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  have hM0' : ‖(M0 : ℂ_[q])‖ = ((q : ℝ) ^ v)⁻¹ := by rw [hM0, zpow_neg, zpow_natCast]
  have hqm : ‖(q : ℂ_[q]) ^ m‖ = ((q : ℝ) ^ m)⁻¹ := by rw [norm_pow, norm_prime_padicComplex₃, inv_pow]
  have hqc : ‖(q : ℂ_[q]) ^ c0‖ = ((q : ℝ) ^ c0)⁻¹ := by rw [norm_pow, norm_prime_padicComplex₃, inv_pow]
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℝ, Bv = (q : ℝ) ^ c0 * (q : ℝ) ^ v * (q : ℝ) ^ c3 / (q : ℝ) ^ m :=
    ⟨_, rfl⟩
  have hB : (q : ℝ) ^ (-((m : ℤ) - ((c0 : ℤ) + c3 + v))) = Bv := by
    rw [hBv, show -((m : ℤ) - ((c0 : ℤ) + c3 + v)) = (c0 : ℤ) + (v : ℤ) + c3 - (m : ℤ) by ring,
      zpow_sub₀ hq0.ne', zpow_add₀ hq0.ne', zpow_add₀ hq0.ne', zpow_natCast, zpow_natCast,
      zpow_natCast]
  rw [hB]
  have hp3 : (0 : ℝ) < (q : ℝ) ^ c3 := zpow_pos hq0 _
  have hBv0 : 0 ≤ Bv := by rw [hBv]; positivity
  have hYb : ‖Y‖ ≤ Bv := by
    have e := congrArg norm hLY
    rw [norm_mul, norm_mul, norm_mul, hqm, hqc, hM0'] at e
    have e2 : ‖Y‖ = (q : ℝ) ^ c0 * (q : ℝ) ^ v * (((q : ℝ) ^ m)⁻¹ * ‖L‖) := by
      rw [e]; field_simp
    calc ‖Y‖ = _ := e2
      _ ≤ (q : ℝ) ^ c0 * (q : ℝ) ^ v * (((q : ℝ) ^ m)⁻¹ * (q : ℝ) ^ c3) := by gcongr
      _ = Bv := by rw [hBv]; ring
  have hlab : ∀ i, ‖la i‖ ≤ (q : ℝ) ^ v * (q : ℝ) ^ c3 := fun i => by
    have h := hla i
    rw [norm_mul, hM0'] at h
    calc ‖la i‖ = (q : ℝ) ^ v * (((q : ℝ) ^ v)⁻¹ * ‖la i‖) := by field_simp
      _ ≤ (q : ℝ) ^ v * (q : ℝ) ^ c3 := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : ℂ_[q], E = ∑ i, (n i : ℂ_[q]) *
      ∑ s : Fin D, (PadicIntToPadicComplex₇ (rq s) - (r s : ℂ_[q])) * (ψ ^ (s : ℕ)) (la i) := ⟨_, rfl⟩
  have hT : ∑ i, (n i : ℂ_[q]) * x i = Y + E := by
    rw [hY, hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hEb : ‖E‖ ≤ Bv := by
    rw [hE]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hBv0 fun i _ => ?_
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (padicComplex_norm_intCast_le_one _)) ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hBv0 fun s _ => ?_
    rw [norm_mul, norm_ringEquiv_pow_apply₂ ψ hψn]
    calc _ ≤ ((q : ℝ) ^ m)⁻¹ * ((q : ℝ) ^ v * (q : ℝ) ^ c3) :=
          mul_le_mul (norm_padicInt_sub_intCast_le_inv_pow m (r s) (rq s) (hr s)) (hlab i) (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) ^ c0 * (((q : ℝ) ^ m)⁻¹ * ((q : ℝ) ^ v * (q : ℝ) ^ c3)) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1)
      _ = Bv := by rw [hBv]; ring
  rw [hT]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hYb hEb)

theorem kummerBound_from_reciprocity : KummerBoundFromReciprocity := by
  intro P M _ _ q _ d m M0 v D c0 c3 κ b a la x K2 K2μ Em ψ r rq Lg hK hKE hψn hψK hM0 hcuspsGenInertia
    hRec hPsi hH1 hLog hLa hr hx n hn
  obtain ⟨hA, hLψ, hLb⟩ := hLog
  obtain ⟨β, hβE, hβ⟩ := hcuspsGenInertia n hn
  choose hb0 haK ha1 β' hβ'E hβ' using hRec
  have hc : ∀ i, β' i ^ q ^ m ≠ 0 := by
    intro i h; have := hβ' i; rw [h, mul_zero] at this; exact pow_ne_zero _ (hb0 i) this
  have hαeq : (∏ i, a i ^ n i) = (β ^ M0 * ∏ i, β' i ^ (-n i)) ^ q ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm M0 (q ^ m), pow_mul, hβ, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_pow_comm_field₂ (b i), zpow_pow_comm_field₂ (β' i)]
    exact (pow_zpow_mul_zpow_neg_eq _ _ _ _ _ (hβ' i) (hc i)).symm
  have hαK : (∏ i, a i ^ n i) ∈ K2 := prod_mem fun i _ => zpow_mem (haK i) _
  have hα1 : ‖(∏ i, a i ^ n i) - 1‖ < 1 :=
    principalUnit_prod _ _ fun i _ => principalUnit_zpow (ha1 i) _
  have hβ0E : β ^ M0 * ∏ i, β' i ^ (-n i) ∈ Em :=
    mul_mem (pow_mem hβE _) (prod_mem fun i _ => zpow_mem (hβ'E i) _)
  obtain ⟨β2, hβ2K, hβ2⟩ := hPsi _ (hK hαK) (principalUnit_ne_zero hα1) ⟨_, hβ0E, hαeq.symm⟩
  have hpsα : ∀ s : Fin D, ‖(ψ ^ (s : ℕ)) (∏ i, a i ^ n i) - 1‖ < 1 := fun s => by
    rw [← map_one (ψ ^ (s : ℕ)), ← map_sub, norm_ringEquiv_pow_apply₂ ψ hψn]; exact hα1
  have hα'K : (∏ s : Fin D, (ψ ^ (s : ℕ)) (∏ i, a i ^ n i) ^ r s) ∈ K2 :=
    prod_mem fun s _ => zpow_mem (ringEquiv_pow_apply_mem_subfield₂ ψ K2 hψK _ _ hαK) _
  have hα'1 : ‖(∏ s : Fin D, (ψ ^ (s : ℕ)) (∏ i, a i ^ n i) ^ r s) - 1‖ < 1 :=
    principalUnit_prod _ _ fun s _ => principalUnit_zpow (hpsα s) _
  obtain ⟨γ, hγK, hγ1, hγ⟩ := hH1 _ hα'K hα'1 ⟨β2, hβ2K, hβ2⟩
  have hLα : Lg (∏ i, a i ^ n i) = ∑ i, (n i : ℂ_[q]) * ((M0 : ℂ_[q]) * la i) := by
    rw [principalUnit_log_prod hA _ _ (fun i _ => principalUnit_zpow (ha1 i) _)]
    exact Finset.sum_congr rfl fun i _ => by rw [principalUnit_log_zpow hA (ha1 i), hLa]
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ_[q],
      Y = ∑ i, (n i : ℂ_[q]) * ∑ s : Fin D, (r s : ℂ_[q]) * (ψ ^ (s : ℕ)) (la i) := ⟨_, rfl⟩
  have hLα' : Lg (∏ s : Fin D, (ψ ^ (s : ℕ)) (∏ i, a i ^ n i) ^ r s) = (M0 : ℂ_[q]) * Y := by
    rw [principalUnit_log_prod hA _ _ (fun s _ => principalUnit_zpow (hpsα s) _)]
    refine (Finset.sum_congr rfl fun s _ => by
      rw [principalUnit_log_zpow hA (hpsα s), principalUnit_log_pow_aut_comm ψ hψn Lg hLψ _ _ hα1, hLα, map_sum]).trans ?_
    simp only [map_mul, map_intCast, map_natCast, Finset.mul_sum, hY]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  have hLγ : ((q : ℂ_[q]) ^ m) * Lg γ = ((q : ℂ_[q]) ^ c0) * ((M0 : ℂ_[q]) * Y) := by
    have h1 := principalUnit_log_pow hA hγ1 (q ^ m)
    have h2 := principalUnit_log_pow hA hα'1 (q ^ c0)
    rw [hγ, h2, hLα'] at h1
    push_cast at h1
    exact h1.symm
  exact norm_sum_intCast_mul_le_zpow q m M0 v c0 c3 hM0 n x la ψ hψn r rq hr hx Y hY (Lg γ) (hLb γ hγK hγ1) hLγ
    (fun i => by rw [← hLa]; exact hLb _ (haK i) (ha1 i))

end Y
end PadicSections
