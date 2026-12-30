import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.Stage


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
variable {A : Arith} {dg : Degree A} {C w : ℕ} {𝒮 : PrimeJetSystems A w} {𝒬 : Finset Nat.Primes} {h7 : ∀ q : 𝒬, 7 ≤ q.1.1} {a T : ℝ}
theorem StageHypothesis.mono (k : HeightReductionLaws dg C) {j β : ℕ} {H H' R R' ε ε' : ℝ} (h : StageHypothesis dg 𝒮 h7 a T j β H R ε) (l : H ≤ H') (l' : R ≤ R') (e : ε ≤ ε') : StageHypothesis dg 𝒮 h7 a T j β H' R' ε' :=
  fun _ X u => let ⟨y, I, f, a, b, c, d⟩ := h _ X u
    ⟨y, I, f, k.lo_mono _ _ _ _ _ _ _ le_rfl l l' a, b, ⟨c.1.trans e, c.2.trans (by have := c.1; gcongr)⟩, d⟩
theorem of_has (Z : JetSumStatement) (k : HeightReductionLaws dg C) {j β : ℕ} {H R e : ℝ} (h2 : 2 ≤ β) (e0 : 0 ≤ e) {P : _ → _ → Prop} (h : Has dg β H R fun V y => ReadsInMean 𝒮 𝒬 a T j V e y ∧ P V y) :
    StageHypothesis dg 𝒮 h7 a T j β H R √e := fun _ X u => by
  obtain ⟨y, I, -, l, m, ⟨f, f0, s, r⟩, -⟩ := h 0 ∅
  have u' := Vars.unif_coord_one h2 0
  obtain ⟨g, rfl⟩ := conj' u'.1 u.1 (sameLaw_of_unif u' u)
  obtain ⟨I', l'⟩ := k.lo_any _ _ _ g _ l
  refine ⟨_, I', fun q => √(f q), l', (A.mean_mv g y).trans m, ⟨by positivity, ?_⟩,
    StageReadingCondition.mv Z k (fun q E u p => Real.le_sqrt_of_sq_le (r q q.2 _ E u p)) (loc_iv β 0) g⟩
  simpa only [Real.sq_sqrt (f0 _), Real.sq_sqrt e0, card_coe, Finset.sum_coe_sort 𝒬 f] using s
theorem to_has (Z : JetSumStatement) (k : HeightReductionLaws dg C) {j β : ℕ} {H R ε e : ℝ} (h2 : 2 ≤ β) (h : StageHypothesis dg 𝒮 h7 a T j β H R ε) (l : ε ^ 2 ≤ e) : Has dg β H R (ReadsInMean 𝒮 𝒬 a T j · e) := fun n I' => by
  have : NeZero β := ⟨by omega⟩
  obtain ⟨y, I, f, lo, m, s, r⟩ := h _ _ (Vars.unif_coord_one h2 n)
  obtain ⟨g, J, d, x⟩ := exists_exchange_disjoint (I.erase (nm β n)) (insert (nm β n) I')
  have d' : Disjoint {nm β n} (I.erase (nm β n) ∪ J) := by simpa using fun h => Finset.disjoint_left.1 d h (by simp)
  have r' := r.mv Z k (loc_iv β n) g
  rw [show variableMap₂ g (iv (coord β n)) = iv (variableMap₂ g (coord β n)) from rfl, Renaming.varMove_eq_of_disjoint x.renaming.1 d'.symm (Vars.dependsOn_coord β n)] at r'
  refine ⟨g • y, J, d.mono_right fun _ h => by simp [h], Finset.insert_eq (nm β n) J ▸ k.low_exchange _ _ _ _ _ g y x d' (k.lo_mono _ _ _ _ _ _ _
    (fun x h => by simp [h, Classical.em]) le_rfl le_rfl lo), (A.mean_mv g y).trans m,
    fun q => if h : q ∈ 𝒬 then f ⟨q, h⟩ ^ 2 else 0, fun q => by dsimp only; split_ifs <;> positivity, ?_, fun q h _ E u p => ?_⟩
  · rw [← Finset.sum_coe_sort, ← card_coe]
    exact (Finset.sum_congr rfl fun q _ => dif_pos q.2).trans_le (s.2.trans (by gcongr))
  · exact (pow_le_pow_left₀ dist_nonneg (r' ⟨q, h⟩ E u p) 2).trans_eq (by simp [h])
theorem root {Q β k b : ℕ} (Q4 : 4 ≤ Q) (h : Q ^ (4 * (k + 2) ^ 2) ≤ β) (h' : β ≤ Q ^ b ^ 2) : ∃ d v, 2 * (k + 2) ≤ d + 1 ∧ d + 1 ≤ b ∧ Q ^ (d + 1) ≤ v ∧
    v ^ (d + 1) ≤ β ∧ β ≤ (v + 1) ^ (d + 1) ∧ v * (Q ^ k) ^ d ≤ Q ^ ((k + 2) * (d + 1)) ∧ Q ^ (d + 1) ^ 2 ≤ β := by
  have β0 : β ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
  have a : 2 * (k + 2) ≤ (Nat.log Q β).sqrt := Nat.le_sqrt'.2 (Nat.le_log_of_pow_le (by omega) (by rwa [mul_pow]))
  obtain ⟨d, e⟩ : ∃ d, (Nat.log Q β).sqrt = d + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have l : Q ^ (d + 1) ^ 2 ≤ β := (Nat.pow_le_pow_right (by omega) (e ▸ Nat.sqrt_le' _)).trans (Nat.pow_log_le_self Q β0)
  have u : β < (Q ^ (d + 4)) ^ (d + 1) := (Nat.lt_pow_succ_log_self (by omega : 1 < Q) β).trans_le (by
    have := Nat.lt_succ_sqrt' (Nat.log Q β)
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by rw [e] at this; simp only [Nat.succ_eq_add_one] at *; nlinarith))
  refine ⟨d, Nat.nthRoot (d + 1) β, e ▸ a, (Nat.pow_le_pow_iff_left two_ne_zero).1 ((Nat.pow_le_pow_iff_right (by omega : 1 < Q)).1 (l.trans h')),
    (Nat.le_nthRoot_iff d.succ_ne_zero).2 (by rwa [← pow_mul, ← sq]), Nat.pow_nthRoot_le_iff.2 (.inr β0), (Nat.lt_pow_nthRoot_add_one d.succ_ne_zero β).le,
    (Nat.mul_le_mul_right _ ((Nat.nthRoot_lt_iff d.succ_ne_zero).2 u).le).trans ?_, l⟩
  rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
theorem ind (Tl : BasicLawsStatement) (Z : JetSumStatement) (k : HeightReductionLaws dg C) [Nonempty 𝒬] {Q N K ν m : ℕ} {r : ℝ≥0} {t S σ H ρ Λ : ℝ} (nu : StageInvariantBounds C w Q N r t S K σ)
    (hq : ∀ q : 𝒬, Q ≤ q.1.1 ∧ q.1.1 ≤ Q ^ 2 ∧ Real.log q.1.1 ≤ t) (TQ : 2 * T ≤ Q) (σ1 : 18 ≤ σ) (H1 : 1 ≤ H) (nH : Real.log Q ^ 2 ≤ H) (ν0 : 0 < ν) (m0 : 0 < m)
    (vH : 2 * (Λ * (ν * m)) ≤ H) (vQ : Λ * (ν * m) < Q) (hc : S ^ ((C * N + (C + 3 + w)) * K) * H ≤ 𝒬.card) (ρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≤ m)
    (cv : ∀ (q : 𝒬) d j (G : NameSampleSpace → MM d → _), j ≤ w → (d + 1) * ν < Q → JetTheory.Unif G → Cv (zj (𝒮 q (h7 q)).1 a T j G) ((d + 1) * ν) 1 2 ρ)
    (base : ∀ j ≤ w, ∀ β, Q ^ (4 * w + 4) ≤ β → β ≤ Q ^ (4 * (2 * w + 22 + 2) ^ 2) → StageHypothesis dg 𝒮 h7 a T j β H (r ^ 3) σ) :
    ∀ i ≤ K, ∀ j ≤ w, ∀ β : ℕ, Q ^ (4 * w + 4) ≤ β → β ≤ Q ^ ((2 * w + 22 + 2) * ((2 * w + 22 + 2) * 2 ^ 2 ^ i)) → Real.log β ≤ Λ →
      StageHypothesis dg 𝒮 h7 a T j β (S ^ ((C * N + (C + 3 + w)) * i) * H) (r ^ 3) ((1 + 2 / K) ^ i * ((2 * w + 2) * K) ^ (j + 1) * σ) := by
  have Q4 := nu.Q4
  have K0 := nu.K0
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.cast_pos.1 K0
  have S1 : 1 ≤ S := by linarith [nu.rS.2.2.2.1]
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have u1 : (1 : ℝ) ≤ (2 * w + 2) * K := by nlinarith
  have up : ∀ i : ℕ, H ≤ S ^ i * H := fun i => le_mul_of_one_le_left (by linarith) (one_le_pow₀ S1)
  have up' : ∀ i j : ℕ, σ ≤ (1 + 2 / K) ^ i * ((2 * w + 2) * K) ^ j * σ := fun i j => le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (one_le_pow₀ u1))
  intro i
  induction i with
  | zero => exact fun _ j hj β b b' _ => (base j hj β b (b'.trans (Nat.pow_le_pow_right (by omega) (by rw [pow_zero, pow_one, ← mul_assoc, ← sq]; omega)))).mono k (up _) le_rfl (up' _ _)
  | succ i ih =>
    intro l j hj β b b' lβ
    rcases le_total β (Q ^ (4 * (2 * w + 22 + 2) ^ 2)) with c | c
    · exact (base j hj β b c).mono k (up _) le_rfl (up' _ _)
    obtain ⟨d, v, d₁, d₂, v₁, v₂, v₃, v₄, v₅⟩ := root (b := (2 * w + 22 + 2) * 2 ^ 2 ^ i) Q4 c (b'.trans_eq (by rw [pow_succ 2 i, pow_mul 2]; congr 1; ring))
    have Qv : Q ≤ v := (Nat.le_self_pow d.succ_ne_zero Q).trans v₁
    have v4 : (4 : ℝ) ≤ v := by exact_mod_cast Q4.trans Qv
    have lv : (d + 1 : ℕ) * Real.log v ≤ Λ := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) (by exact_mod_cast v₂)).trans lβ
    have l1 : 1 ≤ Real.log v := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have dΛ := (le_mul_of_one_le_right (Nat.cast_nonneg _) l1).trans lv
    have nQ : (d + 1) * ν * m < Q := by rw [mul_assoc]; exact_mod_cast (mul_le_mul_of_nonneg_right dΛ (by positivity)).trans_lt vQ
    have nQ' := (Nat.le_mul_of_pos_right _ m0).trans_lt nQ
    have nQ₂ : (((d + 1) * ν * m : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast nQ
    have e : ∀ k, S ^ k * (S ^ (k * i) * H) = S ^ (k * (i + 1)) * H := fun k => by ring
    have y1 := up' i j
    refine (stage Tl Z k (ε := fun x => (1 + 2 / K) ^ i * ((2 * w + 2) * K) ^ j * σ + if x = 0 then (1 + 2 / K) ^ i * ((2 * w + 2) * K) ^ (j + 1) * σ else 0) nu hq TQ hj
      (by omega) ((Nat.le_mul_of_pos_right _ ν0).trans nQ'.le) nQ (le_trans ?_ v₁) v₂ v₃ (H1.trans (up _)) (le_trans ?_ (nH.trans (up _)))
      (le_trans ?_ (vH.trans (up _))) (e _ ▸ le_trans (by gcongr) hc) ?_ (fun q G => cv q d j G hj nQ') fun x hx => ?_).mono k (e _).le le_rfl ?_
    · rw [← pow_mul]
      exact (Nat.mul_le_mul_right _ (show 2 ≤ Q by omega)).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega))
    · exact pow_le_pow_left₀ (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Real.log_le_log (by positivity) nQ₂) 2
    · have : (Q : ℝ) ≤ v := Nat.cast_le.2 Qv
      calc _ ≤ ((d + 1) * ν * m : ℕ) * Real.log (v ^ 2) := by gcongr; nlinarith
        _ = 2 * ((d + 1 : ℕ) * Real.log v * (ν * m)) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ _ := by gcongr
    · refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, one_pow, div_le_one (by positivity), Nat.cast_mul _ m, mul_comm]
      exact le_add_of_le_of_nonneg (by gcongr) zero_le_one
    · have s := (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by positivity) (Nat.sub_le d x))).trans v₄
      have s' : v ≤ v * (Q ^ (2 * w + 22)) ^ (d - x) := Nat.le_mul_of_pos_right _ (by positivity)
      refine (ih (by omega) _ (by omega) _ (((Nat.pow_le_pow_right (by omega) (by omega)).trans v₁).trans s') (s.trans (Nat.pow_le_pow_right (by omega) (by gcongr)))
        ((Real.log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (s.trans ((Nat.pow_le_pow_right (by omega) (by nlinarith)).trans v₅)))).trans lβ)).mono k le_rfl le_rfl ?_
      split_ifs with z
      · rw [z, Nat.sub_zero]; linarith
      · rw [add_zero]; gcongr; omega
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have e₁ : (1 + 2 / K : ℝ) ^ i * ((2 * w + 2) * K) ^ (j + 1) * σ = (2 * w + 2) * K * ((1 + 2 / K) ^ i * ((2 * w + 2) * K) ^ j * σ) := by ring
      rw [pow_succ' (1 + 2 / K : ℝ), mul_assoc (1 + 2 / K : ℝ), mul_assoc (1 + 2 / K : ℝ), e₁]
      generalize (1 + 2 / K : ℝ) ^ i * ((2 * w + 2) * K) ^ j * σ = y at *
      have y0 : 0 ≤ y := by linarith
      have : (j : ℝ) ≤ w := Nat.cast_le.2 hj
      have := inv_le_one_of_one_le₀ K1
      calc _ ≤ (1 + (K : ℝ)⁻¹) * (2 + (w * y + (2 * w + 2) * K * y) + 4) + (6 + σ) := by gcongr; split_ifs <;> first | rfl | positivity
        _ = (1 + (K : ℝ)⁻¹) * (6 + w * y) + (6 + σ) - (2 * w + 2) * y + (1 + 2 / K) * ((2 * w + 2) * K * y) := by field_simp; ring
        _ ≤ (1 + 1) * (6 + w * y) + (6 + σ) - (2 * w + 2) * y + (1 + 2 / K) * ((2 * w + 2) * K * y) := by gcongr
        _ ≤ _ := by linarith
end G

end JetModuleSystems.U
