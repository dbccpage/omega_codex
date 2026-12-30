import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂ AbsoluteGrothendieck.SenDataFromTilt.T1 Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Basic

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem em_add_eq {a b : Cb} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)
  · by_contra hc
    push Not at hc
    have e : a = (a + b) + (-b) := by ring
    have h2 : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      conv_lhs => rw [e]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg] at h2
    exact absurd h2 (not_le.2 (max_lt hc h))

theorem em_k_iff (c : Cb) : c ∈ tiltTeichmullerField p ↔ ∃ n : ℕ, 0 < n ∧ c ^ (p ^ n) = c := by
  have hp := (Fact.out : p.Prime)
  constructor
  · rintro (rfl | ⟨N, hN, hpN, hc⟩)
    · exact ⟨1, one_pos, zero_pow (pow_ne_zero _ hp.ne_zero)⟩
    · obtain ⟨hNQ, hQ0, -⟩ := dvd_prime_pow_totient_sub_one_and_not_dvd (p := p) N hN hpN
      refine ⟨Nat.totient N, Nat.totient_pos.2 hN, ?_⟩
      obtain ⟨d, hd⟩ := hNQ
      have hq : p ^ Nat.totient N = (p ^ Nat.totient N - 1) + 1 := by omega
      rw [hq, pow_succ, hd, pow_mul, hc, one_pow, one_mul]
  · rintro ⟨n, hn, hc⟩
    by_cases h0 : c = 0
    · exact Or.inl h0
    · right
      have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
      refine ⟨p ^ n - 1, by omega, ?_, ?_⟩
      · intro hd
        have hdp : p ∣ p ^ n := dvd_pow_self p hn.ne'
        have : p ∣ p ^ n - (p ^ n - 1) := Nat.dvd_sub hdp hd
        rw [Nat.sub_sub_self h1.le] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      · have : c ^ (p ^ n - 1) * c = 1 * c := by
          rw [← pow_succ, Nat.sub_add_cancel h1.le, hc, one_mul]
        exact mul_right_cancel₀ h0 this

theorem em_pow_iter {c : Cb} {n : ℕ} (hc : c ^ (p ^ n) = c) (k : ℕ) :
    c ^ (p ^ (n * k)) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

theorem em_k_ops {x y : Cb} (hx : x ∈ tiltTeichmullerField p) (hy : y ∈ tiltTeichmullerField p) :
    x + y ∈ tiltTeichmullerField p ∧ x * y ∈ tiltTeichmullerField p ∧ -x ∈ tiltTeichmullerField p ∧ x⁻¹ ∈ tiltTeichmullerField p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha, hxa⟩ := (em_k_iff x).1 hx
  obtain ⟨b, hb, hyb⟩ := (em_k_iff y).1 hy
  have hx' := em_pow_iter hxa b
  have hy' := em_pow_iter hyb a
  rw [mul_comm b a] at hy'
  refine ⟨(em_k_iff _).2 ⟨a * b, Nat.mul_pos ha hb, ?_⟩,
    (em_k_iff _).2 ⟨a * b, Nat.mul_pos ha hb, ?_⟩,
    (em_k_iff _).2 ⟨a, ha, ?_⟩, (em_k_iff _).2 ⟨a, ha, ?_⟩⟩
  · rw [add_pow_char_pow, hx', hy']
  · rw [mul_pow, hx', hy']
  · have e : -x = 0 - x := by ring
    rw [e, sub_pow_char_pow, zero_pow (pow_ne_zero _ hp.ne_zero), hxa]
  · rw [inv_pow, hxa]

theorem em_k_norm {x : Cb} (hx : x ∈ tiltTeichmullerField p) (h0 : x ≠ 0) : ‖x‖ = 1 := by
  rcases hx with rfl | ⟨N, hN, -, hxN⟩
  · exact absurd rfl h0
  · have h1 : ‖x‖ ^ N = 1 := by rw [← norm_pow, hxN, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h1

theorem em_k_le {x : Cb} (hx : x ∈ tiltTeichmullerField p) : ‖x‖ ≤ 1 := by
  by_cases h0 : x = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · exact (em_k_norm hx h0).le

theorem em_zero_mem : (0 : Cb) ∈ tiltTeichmullerField p := Or.inl rfl

theorem em_one_mem : (1 : Cb) ∈ tiltTeichmullerField p :=
  Or.inr ⟨1, one_pos, fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h), one_pow 1⟩

theorem em_rootT {c : ℂ_[p]} {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) (hc : c ^ N = 1) :
    c ∈ teichmullerSetCp p := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have hζ' : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] ζ) N :=
    hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hc
  refine Or.inr ⟨ζ ^ i, ⟨N, hN, hpN, ?_⟩, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · rw [map_pow, hi]

theorem em_k_fix (TD : CyclotomicTiltData p Cb) (σ : baseGaloisGroup p) {x : Cb} (hx : x ∈ tiltTeichmullerField p) :
    σ • x = x := by
  have hx' := hx
  rcases hx' with rfl | ⟨N, hN, hpN, hxN⟩
  · exact smul_zero σ
  have hc : TD.sharp x ^ N = 1 := by rw [← map_pow, hxN, map_one]
  have hsw : ‖(toPreTiltData TD).sharp x - TD.sharp x‖ ≤ (p : ℝ)⁻¹ := by
    show ‖TD.sharp x - TD.sharp x‖ ≤ _
    rw [sub_self, norm_zero]; positivity
  exact smul_teichmuller_lift_eq (toPreTiltData TD) (em_rootT hN hpN hc) hx hsw σ

theorem em_k (TD : CyclotomicTiltData p Cb) : tiltTeichmullerFieldProps p TD :=
  ⟨em_zero_mem, em_one_mem, fun _ hx _ hy => em_k_ops hx hy,
    fun _ hx h0 => em_k_norm hx h0, fun σ _ hx => em_k_fix TD σ hx⟩

variable (TD : CyclotomicTiltData p Cb)

theorem em_eps_ne (n : ℕ) : TD.eps n ≠ 0 := by
  intro h
  have := preTiltData_norm_eps (toPreTiltData TD) n
  change ‖TD.eps n‖ = 1 at this
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem tiltUniformizer_succ_pow_prime (m : ℕ) : normFieldUniformizer p TD (m + 1) ^ p = normFieldUniformizer p TD m := by
  unfold normFieldUniformizer; rw [sub_pow_char, one_pow, TD.eps_pow]

theorem tiltUniformizer_pow_prime_pow_eq_level_zero (m : ℕ) : normFieldUniformizer p TD m ^ (p ^ m) = normFieldUniformizer p TD 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, tiltUniformizer_succ_pow_prime, ih]

theorem em_eps_pow (n k : ℕ) : TD.eps (n + k) ^ (p ^ k) = TD.eps n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, TD.eps_pow, ih]

theorem norm_tiltUniformizer_pow_eq_rpow (m : ℕ) :
    ‖normFieldUniformizer p TD m‖ ^ (p ^ m) = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
  rw [← norm_pow, tiltUniformizer_pow_prime_pow_eq_level_zero]; exact TD.norm_eps_sub_one

theorem norm_tiltUniformizer_pos_and_lt_one (m : ℕ) : 0 < ‖normFieldUniformizer p TD m‖ ∧ ‖normFieldUniformizer p TD m‖ < 1 := by
  have h := norm_tiltUniformizer_pow_eq_rpow TD m
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by positivity
  have hlt : (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.2 (div_pos (by linarith) (by linarith)))
  have hn : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  constructor
  · by_contra hc
    push Not at hc
    have h0 : ‖normFieldUniformizer p TD m‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [h0, zero_pow hn] at h
    linarith
  · by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := p ^ m) hc
    linarith

theorem tiltUniformizer_ne_zero (m : ℕ) : normFieldUniformizer p TD m ≠ 0 :=
  norm_pos_iff.1 (norm_tiltUniformizer_pos_and_lt_one TD m).1

theorem em_vp0_le (m : ℕ) (hm : 1 ≤ m) :
    ‖normFieldUniformizer p TD 0‖ ≤ (p : ℝ)⁻¹ * ‖normFieldUniformizer p TD m‖ := by
  set a := ‖normFieldUniformizer p TD m‖ with ha
  obtain ⟨ha0, ha1⟩ := norm_tiltUniformizer_pos_and_lt_one TD m
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set q := p ^ m with hq
  have hqp : p ≤ q := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hq1 : 1 ≤ q := le_trans hp.one_lt.le hqp
  have h0 : ‖normFieldUniformizer p TD 0‖ = a ^ q := by rw [ha, ← norm_pow, tiltUniformizer_pow_prime_pow_eq_level_zero]
  rw [h0]
  have hsplit : a ^ q = a ^ (q - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ ha0.le
  have hqpos : 0 < q := by omega
  have hkey : (a ^ (q - 1)) ^ q ≤ ((p : ℝ)⁻¹) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hA : a ^ q = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
      rw [ha, hq]; exact norm_tiltUniformizer_pow_eq_rpow TD m
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    have hq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    rw [hcast, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hpm]
    nlinarith
  exact (pow_le_pow_iff_left₀ (pow_nonneg ha0.le _) (by positivity) hqpos.ne').1 hkey

end Basic


section Laurent

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb) (m : ℕ)

def isUniformizerLaurentPoly (y : Cb) : Prop :=
  ∃ (s : Finset ℤ) (c : ℤ → Cb), (∀ i, c i ∈ tiltTeichmullerField p) ∧ y = ∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i

variable {TD m}

theorem isUniformizerLaurentPoly_mono {a : Cb} (ha : a ∈ tiltTeichmullerField p) (j : ℤ) :
    isUniformizerLaurentPoly TD m (a * normFieldUniformizer p TD m ^ j) :=
  ⟨{j}, fun _ => a, fun _ => ha, by simp⟩

theorem isUniformizerLaurentPoly_zero : isUniformizerLaurentPoly TD m (0 : Cb) :=
  ⟨∅, fun _ => 0, fun _ => em_zero_mem, by simp⟩

theorem isUniformizerLaurentPoly_add {y z : Cb} (hy : isUniformizerLaurentPoly TD m y) (hz : isUniformizerLaurentPoly TD m z) :
    isUniformizerLaurentPoly TD m (y + z) := by
  classical
  obtain ⟨s, c, hc, rfl⟩ := hy
  obtain ⟨t, d, hd, rfl⟩ := hz
  have hc' : ∀ i, (if i ∈ s then c i else 0) ∈ tiltTeichmullerField p := fun i => by
    split_ifs
    · exact hc i
    · exact em_zero_mem
  have hd' : ∀ i, (if i ∈ t then d i else 0) ∈ tiltTeichmullerField p := fun i => by
    split_ifs
    · exact hd i
    · exact em_zero_mem
  refine ⟨s ∪ t, fun i => (if i ∈ s then c i else 0) + (if i ∈ t then d i else 0),
    fun i => (em_k_ops (hc' i) (hd' i)).1, ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]

theorem isUniformizerLaurentPoly_neg {y : Cb} (hy : isUniformizerLaurentPoly TD m y) : isUniformizerLaurentPoly TD m (-y) := by
  obtain ⟨s, c, hc, rfl⟩ := hy
  refine ⟨s, fun i => -c i, fun i => (em_k_ops (hc i) (hc i)).2.2.1, ?_⟩
  simp [Finset.sum_neg_distrib, neg_mul]

theorem isUniformizerLaurentPoly_sum {ι : Type*} (t : Finset ι) (f : ι → Cb)
    (hf : ∀ i ∈ t, isUniformizerLaurentPoly TD m (f i)) : isUniformizerLaurentPoly TD m (∑ i ∈ t, f i) :=
  Finset.sum_induction f (isUniformizerLaurentPoly TD m) (fun _ _ => isUniformizerLaurentPoly_add) isUniformizerLaurentPoly_zero hf

theorem isUniformizerLaurentPoly_mul_mono {y a : Cb} (hy : isUniformizerLaurentPoly TD m y) (ha : a ∈ tiltTeichmullerField p) (j : ℤ) :
    isUniformizerLaurentPoly TD m (y * (a * normFieldUniformizer p TD m ^ j)) := by
  obtain ⟨s, c, hc, rfl⟩ := hy
  refine ⟨s.map (Equiv.addRight j).toEmbedding, fun i => c (i - j) * a,
    fun i => (em_k_ops (hc _) ha).2.1, ?_⟩
  rw [Finset.sum_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]
  rw [zpow_add₀ (tiltUniformizer_ne_zero TD m)]
  ring

theorem isUniformizerLaurentPoly_mul {y z : Cb} (hy : isUniformizerLaurentPoly TD m y) (hz : isUniformizerLaurentPoly TD m z) :
    isUniformizerLaurentPoly TD m (y * z) := by
  obtain ⟨t, d, hd, rfl⟩ := hz
  rw [Finset.mul_sum]
  exact isUniformizerLaurentPoly_sum _ _ fun j _ => isUniformizerLaurentPoly_mul_mono hy (hd j) j

theorem isUniformizerLaurentPoly_one : isUniformizerLaurentPoly TD m (1 : Cb) := by
  have h := isUniformizerLaurentPoly_mono (TD := TD) (m := m) em_one_mem 0
  simpa using h

theorem em_L_LP {y : Cb} (hy : y ∈ uniformizerLaurentSet p TD m) : isUniformizerLaurentPoly TD m y := by
  obtain ⟨i0, N, c, hc, rfl⟩ := hy
  have h1 : isUniformizerLaurentPoly TD m (∑ i ∈ Finset.range N, c i * normFieldUniformizer p TD m ^ i) :=
    isUniformizerLaurentPoly_sum _ _ fun i _ => by
      have := isUniformizerLaurentPoly_mono (TD := TD) (m := m) (hc i) (i : ℤ)
      rwa [zpow_natCast] at this
  have h2 := isUniformizerLaurentPoly_mul_mono h1 em_one_mem i0
  rw [one_mul, mul_comm] at h2
  exact h2

theorem isUniformizerLaurentPoly_L {y : Cb} (hy : isUniformizerLaurentPoly TD m y) : y ∈ uniformizerLaurentSet p TD m := by
  classical
  obtain ⟨s, c, hc, rfl⟩ := hy
  set M : ℕ := s.sup Int.natAbs with hMdef
  have hM : ∀ i ∈ s, -(M : ℤ) ≤ i ∧ i ≤ M := fun i hi => by
    have h1 : i.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hi
    have h2 : ((i.natAbs : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1
    rcases Int.natAbs_eq i with h | h <;> constructor <;> omega
  refine ⟨-(M : ℤ), 2 * M + 1, fun n => if ((n : ℤ) - M) ∈ s then c ((n : ℤ) - M) else 0,
    fun n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hc _
    · exact em_zero_mem
  have hv := tiltUniformizer_ne_zero TD m
  rw [Finset.mul_sum]
  have e1 : ∀ n ∈ Finset.range (2 * M + 1), normFieldUniformizer p TD m ^ (-(M : ℤ)) *
      ((if ((n : ℤ) - M) ∈ s then c ((n : ℤ) - M) else 0) * normFieldUniformizer p TD m ^ n) =
      if ((n : ℤ) - M) ∈ s then c ((n : ℤ) - M) * normFieldUniformizer p TD m ^ ((n : ℤ) - M) else 0 := by
    intro n _
    split_ifs
    · rw [sub_eq_add_neg, zpow_add₀ hv, zpow_natCast]; ring
    · simp
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun n => (n : ℤ) - M) (fun i => (i + M).toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact hn.2
  · intro i hi
    have := hM i hi
    simp only [Finset.mem_filter, Finset.mem_range]
    have e : (((i + M).toNat : ℕ) : ℤ) = i + M := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    rw [e]
    simpa using hi
  · intro n _
    show ((n : ℤ) - M + M).toNat = n
    omega
  · intro i hi
    have := hM i hi
    show (((i + M).toNat : ℕ) : ℤ) - M = i
    omega
  · intro n _
    rfl

variable (TD m) in
def uniformizerLaurentSubring : Subring Cb where
  carrier := {y | isUniformizerLaurentPoly TD m y}
  mul_mem' := isUniformizerLaurentPoly_mul
  one_mem' := isUniformizerLaurentPoly_one
  add_mem' := isUniformizerLaurentPoly_add
  zero_mem' := isUniformizerLaurentPoly_zero
  neg_mem' := isUniformizerLaurentPoly_neg

theorem em_mem_Lsub {y : Cb} : y ∈ uniformizerLaurentSubring TD m ↔ isUniformizerLaurentPoly TD m y := Iff.rfl

variable (TD m) in
theorem em_Em_eq :
    normFieldLevel p TD m = ((uniformizerLaurentSubring TD m).topologicalClosure : Set Cb) := by
  have : uniformizerLaurentSet p TD m = (uniformizerLaurentSubring TD m : Set Cb) :=
    Set.ext fun _ => ⟨em_L_LP, isUniformizerLaurentPoly_L⟩
  unfold normFieldLevel
  rw [this]
  rfl

theorem em_lead (s : Finset ℤ) (c : ℤ → Cb) (hc : ∀ i, c i ∈ tiltTeichmullerField p)
    (h0 : ∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i ≠ 0) :
    ∃ (i0 : ℤ) (a r : Cb), a ∈ tiltTeichmullerField p ∧ a ≠ 0 ∧ isUniformizerLaurentPoly TD m r ∧
      ∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i = a * normFieldUniformizer p TD m ^ i0 + r ∧
      ‖r‖ < ‖normFieldUniformizer p TD m‖ ^ i0 ∧
      ‖∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i‖ = ‖normFieldUniformizer p TD m‖ ^ i0 ∧
      ∀ i ∈ s, c i ≠ 0 → i0 ≤ i := by
  classical
  obtain ⟨hv0, hv1⟩ := norm_tiltUniformizer_pos_and_lt_one TD m
  have hv := tiltUniformizer_ne_zero TD m
  set s' := s.filter (fun i => c i * normFieldUniformizer p TD m ^ i ≠ 0) with hs'
  have hsum : ∑ i ∈ s', c i * normFieldUniformizer p TD m ^ i = ∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i :=
    Finset.sum_filter_ne_zero s
  have hne : s'.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [← hsum, hn, Finset.sum_empty] at h0
    exact h0 rfl
  set i0 := s'.min' hne with hi0
  have hi0s : i0 ∈ s' := Finset.min'_mem s' hne
  have hi0s2 := (Finset.mem_filter.1 hi0s)
  have ha0 : c i0 ≠ 0 := fun h => hi0s2.2 (by rw [h, zero_mul])
  set r := ∑ i ∈ s'.erase i0, c i * normFieldUniformizer p TD m ^ i with hr
  have hdec : ∑ i ∈ s, c i * normFieldUniformizer p TD m ^ i = c i0 * normFieldUniformizer p TD m ^ i0 + r := by
    rw [← hsum, hr]
    exact (Finset.add_sum_erase s' (fun i => c i * normFieldUniformizer p TD m ^ i) hi0s).symm
  have hmono : ∀ i, ‖c i * normFieldUniformizer p TD m ^ i‖ ≤ ‖normFieldUniformizer p TD m‖ ^ i := fun i => by
    rw [norm_mul, norm_zpow]
    exact mul_le_of_le_one_left (zpow_nonneg (norm_nonneg _) _) (em_k_le (hc i))
  have hrle : ‖r‖ ≤ ‖normFieldUniformizer p TD m‖ ^ (i0 + 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (norm_nonneg _) _)
      fun i hi => (hmono i).trans ?_
    have hi' := Finset.mem_of_mem_erase hi
    have hne' := Finset.ne_of_mem_erase hi
    have hle : i0 ≤ i := Finset.min'_le s' i hi'
    exact zpow_le_zpow_right_of_le_one₀ hv0 hv1.le (by omega)
  have hrlt : ‖r‖ < ‖normFieldUniformizer p TD m‖ ^ i0 :=
    lt_of_le_of_lt hrle (zpow_lt_zpow_right_of_lt_one₀ hv0 hv1 (by omega))
  have hlead : ‖c i0 * normFieldUniformizer p TD m ^ i0‖ = ‖normFieldUniformizer p TD m‖ ^ i0 := by
    rw [norm_mul, norm_zpow, em_k_norm (hc i0) ha0, one_mul]
  refine ⟨i0, c i0, r, hc i0, ha0, ⟨s'.erase i0, c, hc, rfl⟩, hdec, hrlt, ?_, ?_⟩
  · rw [hdec, em_add_eq (by rw [hlead]; exact hrlt), hlead]
  · intro i hi hci
    have hmem : i ∈ s' := Finset.mem_filter.2 ⟨hi, mul_ne_zero hci (zpow_ne_zero _ hv)⟩
    exact Finset.min'_le s' i hmem

end Laurent


section EmProps

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb) {m : ℕ}

theorem em_k_LP {a : Cb} (ha : a ∈ tiltTeichmullerField p) : isUniformizerLaurentPoly TD m a := by
  have h := isUniformizerLaurentPoly_mono (TD := TD) (m := m) ha 0
  rwa [zpow_zero, mul_one] at h

theorem isUniformizerLaurentPoly_tiltUniformizer : isUniformizerLaurentPoly TD m (normFieldUniformizer p TD m) := by
  have h := isUniformizerLaurentPoly_mono (TD := TD) (m := m) em_one_mem 1
  rwa [zpow_one, one_mul] at h

theorem em_inv_LP {y : Cb} (hy : isUniformizerLaurentPoly TD m y) (h0 : y ≠ 0) :
    y⁻¹ ∈ (uniformizerLaurentSubring TD m).topologicalClosure := by
  obtain ⟨s, c, hc, rfl⟩ := hy
  obtain ⟨i0, a, r, ha, ha0, hr, hdec, hrlt, -, -⟩ := em_lead s c hc h0
  rw [hdec]
  have hv := tiltUniformizer_ne_zero TD m
  set u := a * normFieldUniformizer p TD m ^ i0 with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha0 (zpow_ne_zero _ hv)
  have hunorm : ‖u‖ = ‖normFieldUniformizer p TD m‖ ^ i0 := by
    rw [hu, norm_mul, norm_zpow, em_k_norm ha ha0, one_mul]
  have hainv := (em_k_ops ha ha).2.2.2
  have huinv : u⁻¹ = a⁻¹ * normFieldUniformizer p TD m ^ (-i0) := by rw [hu, mul_inv, zpow_neg]
  set z := r * u⁻¹ with hz
  have hzLP : isUniformizerLaurentPoly TD m z := by
    rw [hz, huinv]; exact isUniformizerLaurentPoly_mul_mono hr hainv (-i0)
  have hz1 : ‖z‖ < 1 := by
    rw [hz, norm_mul, norm_inv, hunorm, ← div_eq_mul_inv,
      div_lt_one (zpow_pos (norm_tiltUniformizer_pos_and_lt_one TD m).1 _)]
    exact hrlt
  have e : u + r = u * (1 - (-z)) := by
    rw [hz, sub_neg_eq_add, mul_add, mul_one, mul_comm r, ← mul_assoc, mul_inv_cancel₀ hu0,
      one_mul]
  rw [e, mul_inv]
  refine Subring.mul_mem _ ?_ ?_
  · apply Subring.le_topologicalClosure
    rw [huinv]
    exact isUniformizerLaurentPoly_mono hainv (-i0)
  · have hg := hasSum_geometric_of_norm_lt_one (ξ := -z) (by rwa [norm_neg])
    show _ ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb)
    refine mem_closure_of_tendsto hg.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    exact Subring.sum_mem _ fun n _ => Subring.pow_mem _ (Subring.neg_mem _ hzLP) n

theorem inv_mem_closure_uniformizerLaurentSubring {x : Cb} (hx : x ∈ (uniformizerLaurentSubring TD m).topologicalClosure) (h0 : x ≠ 0) :
    x⁻¹ ∈ (uniformizerLaurentSubring TD m).topologicalClosure := by
  have hx' : x ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb) := hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx'
  have hinv : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 x⁻¹) := hlim.inv₀ h0
  refine (Subring.isClosed_topologicalClosure _).mem_of_tendsto hinv ?_
  filter_upwards [hlim.eventually_ne h0] with n hn
  exact em_inv_LP TD (hu n) hn

theorem em_inv' {x : Cb} (hx : x ∈ (uniformizerLaurentSubring TD m).topologicalClosure) :
    x⁻¹ ∈ (uniformizerLaurentSubring TD m).topologicalClosure := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact Subring.zero_mem _
  · exact inv_mem_closure_uniformizerLaurentSubring TD hx h0

theorem em_zpow {x : Cb} (hx : x ∈ (uniformizerLaurentSubring TD m).topologicalClosure) (i : ℤ) :
    x ^ i ∈ (uniformizerLaurentSubring TD m).topologicalClosure := by
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact Subring.pow_mem _ hx n
  · rw [zpow_neg, zpow_natCast]; exact em_inv' TD (Subring.pow_mem _ hx n)

theorem em_norm {x : Cb} (hx : x ∈ (uniformizerLaurentSubring TD m).topologicalClosure) (h0 : x ≠ 0) :
    ∃ i : ℤ, ‖x‖ = ‖normFieldUniformizer p TD m‖ ^ i := by
  have hx' : x ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb) := hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ‖x‖ (norm_pos_iff.2 h0)
  rw [dist_eq_norm] at hxy
  have hyx : ‖y‖ = ‖x‖ := by
    have e : y = x + (y - x) := by ring
    rw [e, em_add_eq (by rwa [norm_sub_rev])]
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hyx; exact h0 (norm_eq_zero.1 hyx.symm)
  have hyLP : isUniformizerLaurentPoly TD m y := hy
  obtain ⟨s, c, hc, rfl⟩ := hyLP
  obtain ⟨i0, -, -, -, -, -, -, -, hn, -⟩ := em_lead s c hc hy0
  exact ⟨i0, by rw [← hyx, hn]⟩

include TD in
theorem em_smul_cont (σ : baseGaloisGroup p) : Continuous fun x : Cb => σ • x := by
  have h := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ) 1
    (fun x => by rw [one_mul]; exact (TD.isom σ x).le)
  exact h

include TD in
theorem em_E0_closed : IsClosed (tiltKerChiFixed p : Set Cb) := by
  have e : (tiltKerChiFixed p : Set Cb) = ⋂ σ ∈ cyclotomicCharKer p, {x | σ • x = x} := by
    ext x; simp [tiltKerChiFixed, isFixedBySubgroup]
  rw [e]
  exact isClosed_biInter fun σ _ => isClosed_eq (em_smul_cont TD σ) continuous_id

theorem isUniformizerLaurentPoly_E0 {y : Cb} (hy : isUniformizerLaurentPoly TD m y) : y ∈ (tiltKerChiFixed p : Set Cb) := by
  obtain ⟨s, c, hc, rfl⟩ := hy
  intro σ hσ
  have he := smul_eps_of_mem_cyclotomicCharKer (toPreTiltData TD) σ hσ m
  change σ • TD.eps m = TD.eps m at he
  have hvp : σ • normFieldUniformizer p TD m = normFieldUniformizer p TD m := by
    unfold normFieldUniformizer; rw [smul_sub, smul_one, he]
  show MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_zpow₀]
  show σ • c i * (σ • normFieldUniformizer p TD m) ^ i = _
  rw [hvp, em_k_fix TD σ (hc i)]

theorem isUniformizerLaurentPoly_succ {y : Cb} (hy : isUniformizerLaurentPoly TD m y) : isUniformizerLaurentPoly TD (m + 1) y := by
  obtain ⟨s, c, hc, rfl⟩ := hy
  refine isUniformizerLaurentPoly_sum _ _ fun i _ => ?_
  have h := isUniformizerLaurentPoly_mono (TD := TD) (m := m + 1) (hc i) ((p : ℤ) * i)
  rwa [zpow_mul, zpow_natCast, tiltUniformizer_succ_pow_prime] at h

theorem isUniformizerLaurentPoly_le {a b : ℕ} (hab : a ≤ b) {y : Cb} (hy : isUniformizerLaurentPoly TD a y) :
    isUniformizerLaurentPoly TD b y := by
  induction b, hab using Nat.le_induction with
  | base => exact hy
  | succ b _ ih => exact isUniformizerLaurentPoly_succ TD ih

theorem em_cl_le {a b : ℕ} (hab : a ≤ b) :
    (uniformizerLaurentSubring TD a).topologicalClosure ≤ (uniformizerLaurentSubring TD b).topologicalClosure :=
  Subring.topologicalClosure_mono fun _ hy => isUniformizerLaurentPoly_le TD hab hy

theorem em_eps_LP {n : ℕ} (hn : n ≤ m) : isUniformizerLaurentPoly TD m (TD.eps n) := by
  have e : TD.eps n = (normFieldUniformizer p TD m + 1) ^ (p ^ (m - n)) := by
    unfold normFieldUniformizer
    rw [sub_add_cancel]
    have h := em_eps_pow TD n (m - n)
    rw [Nat.add_sub_cancel' hn] at h
    exact h.symm
  rw [e]
  exact (uniformizerLaurentSubring TD m).pow_mem ((uniformizerLaurentSubring TD m).add_mem (isUniformizerLaurentPoly_tiltUniformizer TD)
    (uniformizerLaurentSubring TD m).one_mem) _

theorem normFieldLevelProps_holds : normFieldLevelProps p TD := by
  intro m _
  rw [em_Em_eq TD m, em_Em_eq TD (m + 1)]
  set E := (uniformizerLaurentSubring TD m).topologicalClosure with hE
  refine ⟨E.zero_mem, E.one_mem, fun x hx y hy =>
    ⟨E.add_mem hx hy, E.mul_mem hx hy, E.neg_mem hx, em_inv' TD hx⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact closure_minimal (fun y hy => isUniformizerLaurentPoly_E0 TD hy) (em_E0_closed TD)
  · exact em_cl_le TD (Nat.le_succ m)
  · intro n hn; exact Subring.le_topologicalClosure _ (em_eps_LP TD hn)
  · intro a ha; exact Subring.le_topologicalClosure _ (em_k_LP TD ha)
  · intro x hx h0; exact em_norm TD hx h0

end EmProps

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
