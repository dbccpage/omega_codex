import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecomposition.ChangeOfBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecomposition.TateOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb)

theorem tilt_eps_add_pow_prime_pow (m n : ℕ) : TD.eps (m + n) ^ (p ^ n) = TD.eps m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, pow_succ', pow_mul, show m + (n + 1) = (m + n) + 1 by omega, TD.eps_pow]

theorem tiltUniformizer_add_pow_prime_pow (m n : ℕ) : normFieldUniformizer p TD (m + n) ^ (p ^ n) = normFieldUniformizer p TD m := by
  unfold normFieldUniformizer
  rw [sub_pow_char_pow, one_pow, tilt_eps_add_pow_prime_pow]

theorem norm_tilt_eps_eq_one (n : ℕ) : ‖TD.eps n‖ = 1 := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.preTiltData_norm_eps (AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.toPreTiltData TD) n

theorem one_lt_prime_cast_real : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem norm_tiltUniformizer_pow_prime_pow (m : ℕ) :
    ‖normFieldUniformizer p TD m‖ ^ (p ^ m) = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
  have h := tiltUniformizer_add_pow_prime_pow TD 0 m
  rw [zero_add] at h
  rw [← norm_pow, h]
  simpa [normFieldUniformizer] using TD.norm_eps_sub_one

theorem norm_tiltUniformizer_eq_rpow (m : ℕ) :
    ‖normFieldUniformizer p TD m‖ = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1)) / (p : ℝ) ^ m) := by
  have hp := one_lt_prime_cast_real (p := p)
  have h := norm_tiltUniformizer_pow_prime_pow TD m
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  rw [← Real.rpow_natCast] at h
  have := congrArg (fun z : ℝ => z ^ ((1 : ℝ) / ((p : ℝ) ^ m : ℝ))) h
  rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity)] at this
  push_cast at this
  rw [mul_one_div_cancel hpos.ne', Real.rpow_one] at this
  rw [this]; congr 1; ring

theorem norm_tiltUniformizer_pos (m : ℕ) : 0 < ‖normFieldUniformizer p TD m‖ := by
  rw [norm_tiltUniformizer_eq_rpow]; exact Real.rpow_pos_of_pos (by have := one_lt_prime_cast_real (p := p); linarith) _

theorem norm_tiltUniformizer_lt_one (m : ℕ) : ‖normFieldUniformizer p TD m‖ < 1 := by
  rw [norm_tiltUniformizer_eq_rpow]
  have hp := one_lt_prime_cast_real (p := p)
  apply Real.rpow_lt_one_of_one_lt_of_neg hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h3 : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) h1
  rw [neg_div]; exact neg_neg_of_pos (div_pos h3 h2)

theorem inv_norm_tiltUniformizer_eq_tateSenConstTwo (m : ℕ) : ‖normFieldUniformizer p TD m‖⁻¹ = tateSenConstTwo p m := by
  rw [norm_tiltUniformizer_eq_rpow, ← Real.rpow_neg (by have := one_lt_prime_cast_real (p := p); linarith), tateSenConstTwo]
  congr 1
  have hp := one_lt_prime_cast_real (p := p)
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ^ (1 - (m : ℝ)) = (p : ℝ) / (p : ℝ) ^ m := by
    rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.rpow_natCast]
  rw [h2]; field_simp

theorem one_le_tateSenConstTwo (m : ℕ) : 1 ≤ tateSenConstTwo p m := by
  have hp := one_lt_prime_cast_real (p := p)
  unfold tateSenConstTwo
  apply Real.one_le_rpow hp.le
  apply div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)

def normFieldLevelSubfield (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) : Subfield Cb where
  carrier := normFieldLevel p TD m
  zero_mem' := (hEm m hm).1
  one_mem' := (hEm m hm).2.1
  add_mem' := fun {x y} hx hy => ((hEm m hm).2.2.1 x hx y hy).1
  mul_mem' := fun {x y} hx hy => ((hEm m hm).2.2.1 x hx y hy).2.1
  neg_mem' := fun {x} hx => ((hEm m hm).2.2.1 x hx x hx).2.2.1
  inv_mem' := fun x hx => ((hEm m hm).2.2.1 x hx x hx).2.2.2

theorem mem_normFieldLevelSubfield_iff (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) {x : Cb} :
    x ∈ normFieldLevelSubfield TD hEm m hm ↔ x ∈ normFieldLevel p TD m := Iff.rfl

theorem tiltUniformizer_mem_normFieldLevelSubfield (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) :
    normFieldUniformizer p TD m ∈ normFieldLevelSubfield TD hEm m hm :=
  sub_mem ((hEm m hm).2.2.2.2.2.1 m le_rfl) (one_mem _)

theorem eps_mem_normFieldLevelSubfield (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n ≤ m) :
    TD.eps n ∈ normFieldLevelSubfield TD hEm m hm :=
  (hEm m hm).2.2.2.2.2.1 n hn

theorem norm_pow_mul_le_norm_sum_of_orthogonal {π : Cb} (N : ℕ) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (b : ℕ → Cb)
    (hb : ∀ i < N, b i ≠ 0 → ∃ z : ℤ, ‖b i‖ = ‖π‖ ^ ((N : ℤ) * z)) :
    ∀ i < N, ‖π‖ ^ i * ‖b i‖ ≤ ‖∑ i ∈ Finset.range N, π ^ i * b i‖ := by
  classical
  intro i hi
  by_cases hbi : b i = 0
  · rw [hbi, norm_zero, mul_zero]; exact norm_nonneg _
  set s := (Finset.range N).filter (fun j => b j ≠ 0) with hs
  have hsum : ∑ j ∈ Finset.range N, π ^ j * b j = ∑ j ∈ s, π ^ j * b j := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h, mul_zero]
  have his : i ∈ s := by simp [hs, Finset.mem_range.mpr hi, hbi]
  have hne : s.Nonempty := ⟨i, his⟩
  have hnorm : ∀ j ∈ s, ∃ z : ℤ, ‖π ^ j * b j‖ = ‖π‖ ^ ((j : ℤ) + (N : ℤ) * z) := by
    intro j hj
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨z, hz⟩ := hb j hj.1 hj.2
    refine ⟨z, ?_⟩
    rw [norm_mul, norm_pow, hz, zpow_add₀ hπ0.ne', zpow_natCast]
  have hpw : Set.Pairwise (s : Set ℕ) (fun j k => ‖π ^ j * b j‖ ≠ ‖π ^ k * b k‖) := by
    intro j hj k hk hjk heq
    obtain ⟨z, hz⟩ := hnorm j hj
    obtain ⟨z', hz'⟩ := hnorm k hk
    rw [hz, hz'] at heq
    have hinj := zpow_right_injective₀ hπ0 hπ1.ne heq
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have h1 : ((j : ℤ) + N * z) % N = (j : ℤ) % N := Int.add_mul_emod_self_left _ _ _
    have h2 : ((k : ℤ) + N * z') % N = (k : ℤ) % N := Int.add_mul_emod_self_left _ _ _
    rw [hinj] at h1
    rw [h1] at h2
    have h3 : (j : ℤ) % N = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjN)
    have h4 : (k : ℤ) % N = k := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hkN)
    rw [h3, h4] at h2
    exact hjk (by omega)
  rw [hsum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hne hpw]
  refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun j => ‖π ^ j * b j‖) his)
  rw [norm_mul, norm_pow]

theorem one_add_pow_eq_sum_range_choose (π : Cb) (N l : ℕ) (hl : l < N) :
    (1 + π) ^ l = ∑ i ∈ Finset.range N, π ^ i * ((l.choose i : ℕ) : Cb) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) fun i hi hni => ?_
  rw [Finset.mem_range, not_lt] at hni
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem sum_one_add_pow_mul_eq_sum_pow_mul_choose (π : Cb) (N : ℕ) (b : ℕ → Cb) :
    ∑ l ∈ Finset.range N, (1 + π) ^ l * b l =
      ∑ i ∈ Finset.range N, π ^ i * ∑ l ∈ Finset.range N, ((l.choose i : ℕ) : Cb) * b l := by
  calc ∑ l ∈ Finset.range N, (1 + π) ^ l * b l
      = ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range N, π ^ i * (((l.choose i : ℕ) : Cb) * b l) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [one_add_pow_eq_sum_range_choose π N l (Finset.mem_range.mp hl), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

theorem tateIndex_ext {t t' : AbsoluteGrothendieck.tateIndex p} (h1 : t.1 = t'.1) (h2 : t.2.1 = t'.2.1) :
    t = t' := by
  obtain ⟨j, k, hk⟩ := t
  obtain ⟨j', k', hk'⟩ := t'
  simp only at h1 h2
  subst h1; subst h2
  rfl

def epsPowIndex (j k : ℕ) (h : k < p ^ j ∧ (0 < j → ¬ p ∣ k)) : AbsoluteGrothendieck.tateIndex p :=
  ⟨j, k, h⟩

@[simp] theorem epsPowIndex_fst (j k : ℕ) (h : k < p ^ j ∧ (0 < j → ¬ p ∣ k)) :
    (epsPowIndex j k h).1 = j := rfl

@[simp] theorem epsPowIndex_snd (j k : ℕ) (h : k < p ^ j ∧ (0 < j → ¬ p ∣ k)) :
    (epsPowIndex j k h).2.1 = k := rfl

theorem epsPowIndexOfNat_aux (n l : ℕ) (h : l ≠ 0 ∧ l < p ^ n) :
    l / p ^ l.factorization p < p ^ (n - l.factorization p) ∧
      (0 < n - l.factorization p → ¬ p ∣ l / p ^ l.factorization p) := by
  have hp : p.Prime := Fact.out
  set v := l.factorization p with hv
  have hdv : p ^ v ∣ l := Nat.ordProj_dvd l p
  have hle : p ^ v ≤ l := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hdv
  have hvn : v < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle h.2)
  refine ⟨?_, fun _ => Nat.not_dvd_ordCompl hp h.1⟩
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add, Nat.sub_add_cancel hvn.le]
  exact h.2

def epsPowIndexOfNat (n l : ℕ) : AbsoluteGrothendieck.tateIndex p :=
  if h : l ≠ 0 ∧ l < p ^ n then
    epsPowIndex (n - l.factorization p) (l / p ^ l.factorization p) (epsPowIndexOfNat_aux n l h)
  else AbsoluteGrothendieck.tateIndexZero p

def natOfEpsPowIndex (n : ℕ) (t : AbsoluteGrothendieck.tateIndex p) : ℕ := p ^ (n - t.1) * t.2.1

theorem epsPowIndexOfNat_fst (n l : ℕ) : (epsPowIndexOfNat (p := p) n l).1 ≤ n := by
  by_cases h : l ≠ 0 ∧ l < p ^ n
  · rw [epsPowIndexOfNat, dif_pos h, epsPowIndex_fst]; exact Nat.sub_le _ _
  · rw [epsPowIndexOfNat, dif_neg h]; exact Nat.zero_le _

theorem natOfEpsPowIndex_g (n l : ℕ) (hl : l < p ^ n) : natOfEpsPowIndex n (epsPowIndexOfNat (p := p) n l) = l := by
  have hp : p.Prime := Fact.out
  by_cases h : l ≠ 0 ∧ l < p ^ n
  · rw [epsPowIndexOfNat, dif_pos h]
    show p ^ (n - (n - l.factorization p)) * (l / p ^ l.factorization p) = l
    have hdv : p ^ l.factorization p ≤ l :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) (Nat.ordProj_dvd l p)
    have hvn : l.factorization p < n :=
      (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hdv h.2)
    rw [Nat.sub_sub_self hvn.le]
    exact Nat.ordProj_mul_ordCompl_eq_self l p
  · have : l = 0 := by by_contra h'; exact h ⟨h', hl⟩
    subst this
    rw [epsPowIndexOfNat, dif_neg h]
    simp [natOfEpsPowIndex, AbsoluteGrothendieck.tateIndexZero]

theorem natOfEpsPowIndex_lt (n : ℕ) (t : AbsoluteGrothendieck.tateIndex p) (ht : t.1 ≤ n) :
    natOfEpsPowIndex n t < p ^ n := by
  have hp : p.Prime := Fact.out
  unfold natOfEpsPowIndex
  calc p ^ (n - t.1) * t.2.1 < p ^ (n - t.1) * p ^ t.1 :=
        Nat.mul_lt_mul_of_pos_left t.2.2.1 (pow_pos hp.pos _)
    _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel ht]

theorem epsPowIndexOfNat_l (n : ℕ) (t : AbsoluteGrothendieck.tateIndex p) (ht : t.1 ≤ n) :
    epsPowIndexOfNat n (natOfEpsPowIndex n t) = t := by
  have hp : p.Prime := Fact.out
  have hlt := natOfEpsPowIndex_lt n t ht
  rcases Nat.eq_zero_or_pos t.1 with hj | hj
  · have hk0 : t.2.1 = 0 := by
      have h1 : t.2.1 < 1 := lt_of_lt_of_eq t.2.2.1 (by rw [hj, pow_zero])
      omega
    have hl0 : natOfEpsPowIndex n t = 0 := by unfold natOfEpsPowIndex; rw [hk0, mul_zero]
    rw [hl0, epsPowIndexOfNat, dif_neg (by simp)]
    exact tateIndex_ext (by rw [hj]; rfl) (by rw [hk0]; rfl)
  · have hpk : ¬ p ∣ t.2.1 := t.2.2.2 hj
    have hk0 : t.2.1 ≠ 0 := by intro h; rw [h] at hpk; exact hpk (dvd_zero p)
    have hl0 : natOfEpsPowIndex n t ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0
    have hfac : (natOfEpsPowIndex n t).factorization p = n - t.1 := by
      unfold natOfEpsPowIndex
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0, Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
    rw [epsPowIndexOfNat, dif_pos ⟨hl0, hlt⟩]
    apply tateIndex_ext
    · show n - (natOfEpsPowIndex n t).factorization p = t.1
      rw [hfac]; omega
    · show natOfEpsPowIndex n t / p ^ (natOfEpsPowIndex n t).factorization p = t.2.1
      rw [hfac]
      unfold natOfEpsPowIndex
      exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)

theorem eps_pow_eq_eps_pow_natOfEpsPowIndex (m n : ℕ) (t : AbsoluteGrothendieck.tateIndex p) (ht : t.1 ≤ n) :
    TD.eps (m + t.1) ^ (t.2.1 : ℕ) = TD.eps (m + n) ^ (natOfEpsPowIndex n t) := by
  unfold natOfEpsPowIndex
  have h := tilt_eps_add_pow_prime_pow TD (m + t.1) (n - t.1)
  rw [show m + t.1 + (n - t.1) = m + n by omega] at h
  rw [pow_mul, h]

theorem hasSum_eps_pow_of_level_le (m n : ℕ) (a : AbsoluteGrothendieck.tateIndex p → Cb)
    (ha : ∀ t, n < t.1 → a t = 0) :
    HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t)
      (∑ l ∈ Finset.range (p ^ n), TD.eps (m + n) ^ l * a (epsPowIndexOfNat n l)) := by
  classical
  set F := (Finset.range (p ^ n)).image (epsPowIndexOfNat (p := p) n) with hF
  have hz : ∀ t ∉ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t = 0 := by
    intro t ht
    by_cases htn : t.1 ≤ n
    · exfalso; apply ht
      rw [hF, Finset.mem_image]
      exact ⟨natOfEpsPowIndex n t, Finset.mem_range.mpr (natOfEpsPowIndex_lt n t htn), epsPowIndexOfNat_l n t htn⟩
    · rw [ha t (by omega), mul_zero]
  have h : HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t)
      (∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) := hasSum_sum_of_ne_finset_zero hz
  convert h using 1
  rw [hF, Finset.sum_image]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [eps_pow_eq_eps_pow_natOfEpsPowIndex TD m n _ (epsPowIndexOfNat_fst n l), natOfEpsPowIndex_g n l (Finset.mem_range.mp hl)]
  · intro l1 hl1 l2 hl2 he
    rw [← natOfEpsPowIndex_g (p := p) n l1 (Finset.mem_range.mp hl1),
      ← natOfEpsPowIndex_g (p := p) n l2 (Finset.mem_range.mp hl2), he]

theorem exists_norm_eq_zpow_of_mem_normFieldLevel (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (x : Cb)
    (hx : x ∈ normFieldLevel p TD m) (hx0 : x ≠ 0) :
    ∃ z : ℤ, ‖x‖ = ‖normFieldUniformizer p TD (m + n)‖ ^ (((p ^ n : ℕ) : ℤ) * z) := by
  obtain ⟨i, hi⟩ := (hEm m hm).2.2.2.2.2.2.2 x hx hx0
  refine ⟨i, ?_⟩
  rw [hi, zpow_mul, zpow_natCast, ← norm_pow, tiltUniformizer_add_pow_prime_pow]

theorem laurent_exists_uniformizer_expansion_over_normFieldLevel (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (y : Cb)
    (hy : y ∈ uniformizerLaurentSet p TD (m + n)) :
    ∃ c : ℕ → Cb, (∀ i, c i ∈ normFieldLevel p TD m) ∧
      y = ∑ i ∈ Finset.range (p ^ n), normFieldUniformizer p TD (m + n) ^ i * c i := by
  classical
  have hp : p.Prime := Fact.out
  set π := normFieldUniformizer p TD (m + n) with hπ
  set N := p ^ n with hN
  have hNpos : 0 < N := pow_pos hp.pos n
  have hπ0 : π ≠ 0 := norm_pos_iff.mp (norm_tiltUniformizer_pos TD (m + n))
  have hπN : π ^ N = normFieldUniformizer p TD m := tiltUniformizer_add_pow_prime_pow TD m n
  let V : Cb → Prop := fun y => ∃ c : ℕ → Cb, (∀ i, c i ∈ normFieldLevel p TD m) ∧
    y = ∑ i ∈ Finset.range N, π ^ i * c i
  have hV0 : V 0 := ⟨0, fun _ => (hEm m hm).1, by simp⟩
  have hVadd : ∀ a b, V a → V b → V (a + b) := by
    rintro a b ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine ⟨c + c', fun i => ((hEm m hm).2.2.1 _ (hc i) _ (hc' i)).1, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]; ring
  have hVmono : ∀ (e : ℤ) (v : Cb), v ∈ normFieldLevel p TD m → V (v * π ^ e) := by
    intro e v hv
    set r := e % (N : ℤ) with hr
    set q := e / (N : ℤ) with hq
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hNpos.ne')
    have hrN : r < N := Int.emod_lt_of_pos _ (by exact_mod_cast hNpos)
    have he : e = r + (N : ℤ) * q := (Int.emod_add_mul_ediv e N).symm
    have hpe : π ^ e = π ^ r.toNat * normFieldUniformizer p TD m ^ q := by
      rw [he, zpow_add₀ hπ0, zpow_mul, zpow_natCast, hπN, ← zpow_natCast, Int.toNat_of_nonneg hr0]
    have hmem : v * normFieldUniformizer p TD m ^ q ∈ normFieldLevel p TD m :=
      (mem_normFieldLevelSubfield_iff TD hEm m hm).mp (mul_mem ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr hv)
        (zpow_mem (tiltUniformizer_mem_normFieldLevelSubfield TD hEm m hm) q))
    refine ⟨fun i => if i = r.toNat then v * normFieldUniformizer p TD m ^ q else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hmem
      · exact (hEm m hm).1
    · have hrt : r.toNat < N := by omega
      rw [hpe]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' (Finset.range N) r.toNat, if_pos (Finset.mem_range.mpr hrt)]
      ring
  obtain ⟨i0, M, c0, hc0, rfl⟩ := hy
  rw [Finset.mul_sum]
  refine Finset.sum_induction _ V hVadd hV0 fun i _ => ?_
  have hci : c0 i ∈ normFieldLevel p TD m := by
    rcases hc0 i with h | h
    · rw [h]; exact (hEm m hm).1
    · exact (hEm m hm).2.2.2.2.2.2.1 (Or.inr h)
  have := hVmono (i0 + i) (c0 i) hci
  convert this using 1
  rw [zpow_add₀ hπ0, zpow_natCast]; ring

theorem eps_pow_coords_eq_zero_of_sum_eq_zero (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → Cb)
    (hd : ∀ l, d l ∈ normFieldLevel p TD m)
    (h0 : ∑ l ∈ Finset.range (p ^ n), (1 + normFieldUniformizer p TD (m + n)) ^ l * d l = 0) :
    ∀ l < p ^ n, d l = 0 := by
  classical
  set π := normFieldUniformizer p TD (m + n) with hπ
  set N := p ^ n with hN
  set e : ℕ → Cb := fun i => ∑ l ∈ Finset.range N, ((l.choose i : ℕ) : Cb) * d l with he
  have heK : ∀ i, e i ∈ normFieldLevel p TD m := fun i =>
    (mem_normFieldLevelSubfield_iff TD hEm m hm).mp (sum_mem fun l _ => mul_mem (natCast_mem _ _)
      ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr (hd l)))
  rw [sum_one_add_pow_mul_eq_sum_pow_mul_choose] at h0
  have horth := norm_pow_mul_le_norm_sum_of_orthogonal N (norm_tiltUniformizer_pos TD (m + n)) (norm_tiltUniformizer_lt_one TD (m + n)) e
    (fun i _ hi0 => exists_norm_eq_zpow_of_mem_normFieldLevel TD hEm m hm n (e i) (heK i) hi0)
  have he0 : ∀ i < N, e i = 0 := by
    intro i hi
    have h1 := horth i hi
    rw [h0, norm_zero] at h1
    have h2 : 0 < ‖π‖ ^ i := pow_pos (norm_tiltUniformizer_pos TD (m + n)) i
    have h3 : ‖e i‖ ≤ 0 := by nlinarith [norm_nonneg (e i)]
    exact norm_le_zero_iff.mp h3
  have key : ∀ j l, l < N → N - l ≤ j → d l = 0 := by
    intro j
    induction j with
    | zero => intro l hl hj; omega
    | succ j ih =>
      intro l hl hj
      have h1 := he0 l hl
      simp only [he] at h1
      rw [Finset.sum_eq_single l] at h1
      · simpa using h1
      · intro l' hl' hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
        · rw [ih l' (Finset.mem_range.mp hl') (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hl) h
  intro l hl
  exact key N l hl (by omega)

theorem inv_norm_tiltUniformizer_pow_le_tateSenConstTwo (m n : ℕ) :
    (‖normFieldUniformizer p TD (m + n)‖ ^ (p ^ n - 1))⁻¹ ≤ tateSenConstTwo p m := by
  rw [← inv_norm_tiltUniformizer_eq_tateSenConstTwo TD m]
  have h0 := norm_tiltUniformizer_pos TD m
  have h1 : ‖normFieldUniformizer p TD m‖ = ‖normFieldUniformizer p TD (m + n)‖ ^ (p ^ n) := by
    rw [← norm_pow, tiltUniformizer_add_pow_prime_pow]
  apply inv_anti₀ h0
  rw [h1]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_tiltUniformizer_lt_one TD (m + n)).le (Nat.sub_le _ _)

theorem exists_eps_pow_coords_norm_le_tateSenConstTwo (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (c : ℕ → Cb)
    (hc : ∀ i, c i ∈ normFieldLevel p TD m) :
    ∃ b' : ℕ → Cb, (∀ l < p ^ n, b' l ∈ normFieldLevel p TD m) ∧
      ∑ i ∈ Finset.range (p ^ n), normFieldUniformizer p TD (m + n) ^ i * c i =
        ∑ l ∈ Finset.range (p ^ n), (1 + normFieldUniformizer p TD (m + n)) ^ l * b' l ∧
      ∀ l < p ^ n, ‖b' l‖ ≤ tateSenConstTwo p m *
        ‖∑ i ∈ Finset.range (p ^ n), normFieldUniformizer p TD (m + n) ^ i * c i‖ := by
  set K := (normFieldLevelSubfield TD hEm m hm).toSubring
  have horth := norm_pow_mul_le_norm_sum_of_orthogonal (p ^ n) (norm_tiltUniformizer_pos TD (m + n)) (norm_tiltUniformizer_lt_one TD (m + n)) c
    (fun i _ hi0 => exists_norm_eq_zpow_of_mem_normFieldLevel TD hEm m hm n (c i) (hc i) hi0)
  obtain ⟨b', hb'K, hb'eq, hb'bd⟩ := AbsoluteGrothendieck.basis_change_one_add_pi_pow Cb K (normFieldUniformizer p TD (m + n)) (p ^ n) c
    (norm_tiltUniformizer_pos TD (m + n)) (norm_tiltUniformizer_lt_one TD (m + n)).le (fun i _ => hc i) horth
  refine ⟨b', fun l hl => hb'K l hl, hb'eq, fun l hl => (hb'bd l hl).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (inv_norm_tiltUniformizer_pow_le_tateSenConstTwo TD m n) (norm_nonneg _)

theorem not_mem_image_epsPowIndexOfNat [DecidableEq (AbsoluteGrothendieck.tateIndex p)] (n : ℕ) (t : AbsoluteGrothendieck.tateIndex p)
    (ht : t ∉ (Finset.range (p ^ n)).image (epsPowIndexOfNat (p := p) n)) : n < t.1 := by
  by_contra h
  push_neg at h
  exact ht (Finset.mem_image.mpr ⟨natOfEpsPowIndex n t, Finset.mem_range.mpr (natOfEpsPowIndex_lt n t h),
    epsPowIndexOfNat_l n t h⟩)

theorem dc_key (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ)
    (a : AbsoluteGrothendieck.tateIndex p → Cb) (y : Cb) (ha : ∀ t, a t ∈ normFieldLevel p TD m)
    (hs : ∀ t, n < t.1 → a t = 0)
    (hy : HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) y) :
    ∀ t, ‖a t‖ ≤ tateSenConstTwo p m * ‖y‖ := by
  classical
  set π := normFieldUniformizer p TD (m + n) with hπ
  set N := p ^ n with hN
  have hyeq : y = ∑ l ∈ Finset.range N, TD.eps (m + n) ^ l * a (epsPowIndexOfNat n l) :=
    hy.unique (hasSum_eps_pow_of_level_le TD m n a hs)
  have heps : TD.eps (m + n) = 1 + π := by rw [hπ, normFieldUniformizer]; ring
  set b : ℕ → Cb := fun l => a (epsPowIndexOfNat n l) with hb
  set e : ℕ → Cb := fun i => ∑ l ∈ Finset.range N, ((l.choose i : ℕ) : Cb) * b l with he
  have heK : ∀ i, e i ∈ normFieldLevel p TD m := fun i =>
    (mem_normFieldLevelSubfield_iff TD hEm m hm).mp (sum_mem fun l _ => mul_mem (natCast_mem _ _)
      ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr (ha _)))
  have hy2 : y = ∑ i ∈ Finset.range N, π ^ i * e i := by
    rw [hyeq, heps]; exact sum_one_add_pow_mul_eq_sum_pow_mul_choose π N b
  obtain ⟨b', hb'm, hb'eq, hb'bd⟩ := exists_eps_pow_coords_norm_le_tateSenConstTwo TD hEm m hm n e heK
  set d : ℕ → Cb := fun l => if l < N then b l - b' l else 0 with hd
  have hdm : ∀ l, d l ∈ normFieldLevel p TD m := by
    intro l
    simp only [hd]
    split_ifs with hl
    · exact (mem_normFieldLevelSubfield_iff TD hEm m hm).mp (sub_mem ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr (ha _))
        ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr (hb'm l hl)))
    · exact (hEm m hm).1
  have hd0 : ∑ l ∈ Finset.range N, (1 + π) ^ l * d l = 0 := by
    have h1 : ∑ l ∈ Finset.range N, (1 + π) ^ l * d l =
        ∑ l ∈ Finset.range N, (1 + π) ^ l * b l - ∑ l ∈ Finset.range N, (1 + π) ^ l * b' l := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [hd, if_pos (Finset.mem_range.mp hl)]; ring
    rw [h1, sum_one_add_pow_mul_eq_sum_pow_mul_choose π N b, ← hb'eq, sub_self]
  have huniq := eps_pow_coords_eq_zero_of_sum_eq_zero TD hEm m hm n d hdm hd0
  intro t
  by_cases ht : n < t.1
  · rw [hs t ht, norm_zero]
    exact mul_nonneg (le_trans zero_le_one (one_le_tateSenConstTwo m)) (norm_nonneg _)
  · push_neg at ht
    have hl : natOfEpsPowIndex n t < N := natOfEpsPowIndex_lt n t ht
    have h1 : b (natOfEpsPowIndex n t) - b' (natOfEpsPowIndex n t) = 0 := by
      have := huniq (natOfEpsPowIndex n t) hl
      simpa only [hd, if_pos hl] using this
    have h2 : a t = b' (natOfEpsPowIndex n t) := by
      have := sub_eq_zero.mp h1
      simpa only [hb, epsPowIndexOfNat_l n t ht] using this
    rw [h2, hy2]
    exact hb'bd _ hl

theorem exists_eps_decomposition_finite_level (hEm : normFieldLevelProps p TD) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (y : Cb)
    (hy : y ∈ uniformizerLaurentSet p TD (m + n)) :
    ∃ a : AbsoluteGrothendieck.tateIndex p → Cb, (∀ t, a t ∈ normFieldLevel p TD m) ∧ (∀ t, n < t.1 → a t = 0) ∧
      HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) y ∧
      ∀ t, ‖a t‖ ≤ tateSenConstTwo p m * ‖y‖ := by
  classical
  obtain ⟨c, hc, hyc⟩ := laurent_exists_uniformizer_expansion_over_normFieldLevel TD hEm m hm n y hy
  obtain ⟨b', hb'm, hb'eq, hb'bd⟩ := exists_eps_pow_coords_norm_le_tateSenConstTwo TD hEm m hm n c hc
  refine ⟨fun t => if t.1 ≤ n then b' (natOfEpsPowIndex n t) else 0, fun t => ?_, fun t ht => ?_, ?_,
    fun t => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hb'm _ (natOfEpsPowIndex_lt n t h)
    · exact (hEm m hm).1
  · exact if_neg (by omega)
  · have h := hasSum_eps_pow_of_level_le TD m n
      (fun t => if t.1 ≤ n then b' (natOfEpsPowIndex n t) else 0) (fun t ht => if_neg (by omega))
    convert h using 1
    rw [hyc, hb'eq]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_pos (epsPowIndexOfNat_fst n l), natOfEpsPowIndex_g n l (Finset.mem_range.mp hl), normFieldUniformizer]
    ring
  · dsimp only
    split_ifs with h
    · rw [hyc]; exact hb'bd _ (natOfEpsPowIndex_lt n t h)
    · rw [norm_zero]
      exact mul_nonneg (le_trans zero_le_one (one_le_tateSenConstTwo m)) (norm_nonneg _)

theorem hasSum_tateIndex_iff_tendsto {f : AbsoluteGrothendieck.tateIndex p → Cb} {x : Cb} :
    HasSum f x ↔ Tendsto (fun F : Finset (AbsoluteGrothendieck.tateIndex p) => ∑ t ∈ F, f t) atTop (𝓝 x) := by
  unfold HasSum
  rw [SummationFilter.unconditional_filter]

theorem exists_eps_decomposition_of_dense (hEm : normFieldLevelProps p TD) (hdense : laurentUnionDense p TD) (m : ℕ)
    (hm : 1 ≤ m) (x : Cb) (hx : x ∈ (tiltKerChiFixed p : Set Cb)) :
    ∃ a : AbsoluteGrothendieck.tateIndex p → Cb, (∀ t, a t ∈ normFieldLevel p TD m) ∧
      HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) x ∧
      ∀ t, ‖a t‖ ≤ tateSenConstTwo p m * ‖x‖ := by
  classical
  have hC2 : 1 ≤ tateSenConstTwo p m := one_le_tateSenConstTwo m
  have hch : ∀ s : ℕ, ∃ n : ℕ, ∃ y ∈ uniformizerLaurentSet p TD (m + n), ‖x - y‖ < 1 / ((s : ℝ) + 1) := by
    intro s
    obtain ⟨m', hm', y, hy, hxy⟩ := hdense m x hx (1 / ((s : ℝ) + 1)) (by positivity)
    exact ⟨m' - m, y, by rw [show m + (m' - m) = m' by omega]; exact hy, hxy⟩
  choose n y hy hxy using hch
  have hex := fun s => exists_eps_decomposition_finite_level TD hEm m hm (n s) (y s) (hy s)
  choose A hA hAs hAsum hAbd using hex
  have hdiff : ∀ s s' t, ‖A s t - A s' t‖ ≤
      tateSenConstTwo p m * max (1 / ((s : ℝ) + 1)) (1 / ((s' : ℝ) + 1)) := by
    intro s s' t
    have hsum : HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) *
        (A s t - A s' t)) (y s - y s') := by
      simpa only [mul_sub] using (hAsum s).sub (hAsum s')
    have hk := dc_key TD hEm m hm (max (n s) (n s')) (fun t => A s t - A s' t) (y s - y s')
      (fun t => (mem_normFieldLevelSubfield_iff TD hEm m hm).mp (sub_mem ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr
        (hA s t)) ((mem_normFieldLevelSubfield_iff TD hEm m hm).mpr (hA s' t))))
      (fun t ht => by
        show A s t - A s' t = 0
        rw [hAs s t (lt_of_le_of_lt (le_max_left _ _) ht),
          hAs s' t (lt_of_le_of_lt (le_max_right _ _) ht), sub_zero]) hsum t
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have e : y s - y s' = -(x - y s) + (x - y s') := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (hxy s').le)
    rw [norm_neg]; exact (hxy s).le
  have hmono : ∀ s s' : ℕ, s ≤ s' → max (1 / ((s : ℝ) + 1)) (1 / ((s' : ℝ) + 1)) = 1 / ((s : ℝ) + 1) := by
    intro s s' h
    apply max_eq_left
    apply one_div_le_one_div_of_le (by positivity)
    have : (s : ℝ) ≤ s' := by exact_mod_cast h
    linarith
  have hcau : ∀ t, CauchySeq (fun s => A s t) := by
    intro t
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (tateSenConstTwo p m / ε)
    refine ⟨N, fun s hs => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((hdiff s N t).trans (le_of_eq (by rw [max_comm, hmono N s hs]))) ?_
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_iff₀ hN1]
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hlim : ∀ t, ∃ v, Tendsto (fun s => A s t) atTop (𝓝 v) :=
    fun t => cauchySeq_tendsto_of_complete (hcau t)
  choose a ha using hlim
  have hyx : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hxy s).le
  have hunif : ∀ s t, ‖a t - A s t‖ ≤ tateSenConstTwo p m * (1 / ((s : ℝ) + 1)) := by
    intro s t
    have h1 : Tendsto (fun s' => ‖A s' t - A s t‖) atTop (𝓝 ‖a t - A s t‖) :=
      ((ha t).sub_const (A s t)).norm
    refine le_of_tendsto h1 (eventually_atTop.mpr ⟨s, fun s' hs' => ?_⟩)
    rw [norm_sub_rev]
    exact (hdiff s s' t).trans (le_of_eq (by rw [hmono s s' hs']))
  refine ⟨a, fun t => ?_, ?_, fun t => ?_⟩
  · exact isClosed_closure.mem_of_tendsto (ha t) (Eventually.of_forall fun s => hA s t)
  · rw [hasSum_tateIndex_iff_tendsto, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨s, hs⟩ := exists_nat_gt (tateSenConstTwo p m / ε)
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hb1 : tateSenConstTwo p m * (1 / ((s : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ hs1]
      have := (div_lt_iff₀ hε).mp hs
      nlinarith
    have hb2 : 1 / ((s : ℝ) + 1) < ε :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hC2) hb1
    refine ⟨(Finset.range (p ^ n s)).image (epsPowIndexOfNat (p := p) (n s)), fun F hF => ?_⟩
    have hzero : ∀ t ∉ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * A s t = 0 := by
      intro t ht
      rw [hAs s t (not_mem_image_epsPowIndexOfNat (n s) t (fun h => ht (hF h))), mul_zero]
    have hFs : ∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * A s t = y s :=
      (hasSum_sum_of_ne_finset_zero hzero).unique (hAsum s)
    rw [dist_eq_norm]
    have h1 : ‖∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * (a t - A s t)‖ ≤
        tateSenConstTwo p m * (1 / ((s : ℝ) + 1)) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
      rw [norm_mul, norm_pow, norm_tilt_eps_eq_one, one_pow, one_mul]
      exact hunif s t
    have e2 : ∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t - x =
        ∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * (a t - A s t) + (y s - x) := by
      rw [← hFs]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e2]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt h1 hb1) ?_)
    rw [norm_sub_rev]; exact lt_trans (hxy s) hb2
  · have h1 : Tendsto (fun s => ‖A s t‖) atTop (𝓝 ‖a t‖) := (ha t).norm
    have h2 : Tendsto (fun s => tateSenConstTwo p m * ‖y s‖) atTop (𝓝 (tateSenConstTwo p m * ‖x‖)) :=
      hyx.norm.const_mul _
    exact le_of_tendsto_of_tendsto' h1 h2 fun s => hAbd s t

theorem normFieldDecomposition_of_laurentUnionDense (hEm : normFieldLevelProps p TD) (hdense : laurentUnionDense p TD) :
    normFieldDecomposition p TD := by
  classical
  intro m hm
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun x hx => exists_eps_decomposition_of_dense TD hEm hdense m hm1 x hx, ?_⟩
  intro a ha hsum t0
  by_contra hne
  have hC2 : 1 ≤ tateSenConstTwo p m := one_le_tateSenConstTwo m
  have hpos : 0 < ‖a t0‖ := norm_pos_iff.mpr hne
  set ε := ‖a t0‖ / (2 * tateSenConstTwo p m) with hε
  have hε0 : 0 < ε := div_pos hpos (by linarith)
  rw [hasSum_tateIndex_iff_tendsto, Metric.tendsto_atTop] at hsum
  obtain ⟨F0, hF0⟩ := hsum ε hε0
  set F := insert t0 F0 with hF
  have hFd := hF0 F (Finset.subset_insert _ _)
  rw [dist_zero_right] at hFd
  set n := F.sup (fun t => t.1) with hn
  set a' : AbsoluteGrothendieck.tateIndex p → Cb := fun t => if t ∈ F then a t else 0 with ha'
  have hsum' : HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a' t)
      (∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) := by
    have h : HasSum (fun t : AbsoluteGrothendieck.tateIndex p => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a' t)
        (∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a' t) :=
      hasSum_sum_of_ne_finset_zero (fun t ht => by
        show TD.eps (m + t.1) ^ (t.2.1 : ℕ) * (if t ∈ F then a t else 0) = 0
        rw [if_neg ht, mul_zero])
    convert h using 1
    exact Finset.sum_congr rfl fun t ht => by
      show TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t = TD.eps (m + t.1) ^ (t.2.1 : ℕ) * (if t ∈ F then a t else 0)
      rw [if_pos ht]
  have hk := dc_key TD hEm m hm1 n a' _ (fun t => by
      simp only [ha']; split_ifs
      · exact ha t
      · exact (hEm m hm1).1)
    (fun t ht => by
      simp only [ha']
      rw [if_neg]
      intro htF
      have := Finset.le_sup (f := fun t : AbsoluteGrothendieck.tateIndex p => t.1) htF
      omega) hsum' t0
  have ha't0 : a' t0 = a t0 := by
    show (if t0 ∈ F then a t0 else 0) = a t0
    exact if_pos (Finset.mem_insert_self t0 F0)
  rw [ha't0] at hk
  have : tateSenConstTwo p m * ‖∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t‖ < ‖a t0‖ := by
    calc tateSenConstTwo p m * ‖∑ t ∈ F, TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t‖
        < tateSenConstTwo p m * ε := mul_lt_mul_of_pos_left hFd (by linarith)
      _ = ‖a t0‖ / 2 := by rw [hε]; field_simp
      _ < ‖a t0‖ := by linarith
  linarith

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
