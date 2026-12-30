import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal

namespace Hironaka

def tuneWeight (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem tuneWeight_def (m : ℕ) (c : ℕ → ℕ) :
    tuneWeight m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem tuneWeight_add' (m : ℕ) (c d : ℕ → ℕ) :
    tuneWeight m (fun j => c j + d j) = tuneWeight m c + tuneWeight m d := by
  simp [tuneWeight, Nat.mul_add, Finset.sum_add_distrib]

theorem tuneWeight_add (m : ℕ) (c d : ℕ → ℕ) :
    tuneWeight m (c + d) = tuneWeight m c + tuneWeight m d :=
  tuneWeight_add' m c d

theorem tuneWeight_mul_left (m n : ℕ) (c : ℕ → ℕ) :
    tuneWeight m (fun j => n * c j) = n * tuneWeight m c := by
  simp [tuneWeight, Finset.mul_sum, Nat.mul_left_comm]

theorem tuneWeight_nsmul (m n : ℕ) (c : ℕ → ℕ) :
    tuneWeight m (n • c) = n * tuneWeight m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, tuneWeight_mul_left]

theorem tuneWeight_single (m i : ℕ) (hi : i ∈ Finset.range m) :
    tuneWeight m (Pi.single i 1) = m - i := by
  rw [tuneWeight_def, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem list_prod_map_range {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section Tuning

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def tuneMonomial (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, derivIdealIter k j J ^ c j

theorem tuneMonomial_def (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    tuneMonomial k J m c = ∏ j ∈ Finset.range m, derivIdealIter k j J ^ c j := rfl

theorem tuneMonomial_zero (J : Ideal S) (m : ℕ) :
    tuneMonomial k J m (fun _ => 0) = ⊤ := by
  simp [tuneMonomial_def, Ideal.one_eq_top]

theorem tuneMonomial_mul' (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    tuneMonomial k J m c * tuneMonomial k J m d = tuneMonomial k J m (fun j => c j + d j) := by
  rw [tuneMonomial_def, tuneMonomial_def, tuneMonomial_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem tuneMonomial_mul (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    tuneMonomial k J m c * tuneMonomial k J m d = tuneMonomial k J m (c + d) :=
  tuneMonomial_mul' k J m c d

private theorem prod_derivIdealIter_pow_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, derivIdealIter k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, derivIdealIter k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem tuneMonomial_pow' (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    tuneMonomial k J m c ^ n = tuneMonomial k J m (fun j => n * c j) := by
  rw [tuneMonomial_def, tuneMonomial_def]
  exact prod_derivIdealIter_pow_pow k J m n c

theorem tuneMonomial_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    tuneMonomial k J m c ^ n = tuneMonomial k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, tuneMonomial_pow']

theorem tuneMonomial_single (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    tuneMonomial k J m (Pi.single i 1) = derivIdealIter k i J := by
  rw [tuneMonomial_def, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def tunedIdeal (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ tuneWeight m c, tuneMonomial k J m c

theorem tunedIdeal_def (J : Ideal S) (m s : ℕ) :
    tunedIdeal k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ tuneWeight m c, tuneMonomial k J m c := rfl

theorem tuneMonomial_le_tunedIdeal (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ tuneWeight m c) : tuneMonomial k J m c ≤ tunedIdeal k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem tunedIdeal_le_iff (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    tunedIdeal k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ tuneWeight m c → tuneMonomial k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (tuneMonomial_le_tunedIdeal k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem tunedIdeal_zero (J : Ideal S) (m : ℕ) : tunedIdeal k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← tuneMonomial_zero k J m]
  exact tuneMonomial_le_tunedIdeal k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem tunedIdeal_antitone (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    tunedIdeal k J m t ≤ tunedIdeal k J m s := by
  rw [tunedIdeal_le_iff]
  intro c hc
  exact tuneMonomial_le_tunedIdeal k J m s c (le_trans h hc)

theorem tunedIdeal_mul_le (J : Ideal S) (m s t : ℕ) :
    tunedIdeal k J m s * tunedIdeal k J m t ≤ tunedIdeal k J m (s + t) := by
  rw [tunedIdeal_def, tunedIdeal_def, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [tuneMonomial_mul']
  refine tuneMonomial_le_tunedIdeal k J m _ _ ?_
  rw [tuneWeight_add']
  exact Nat.add_le_add hc hd

private theorem mul_sup_le {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem derivIdeal_one_eq_one {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : derivIdeal A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact derivIdeal_top A

private theorem tuneWeight_eq_add_of_succ (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    tuneWeight m c = tuneWeight m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have keyc : tuneWeight m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [tuneWeight_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have keyd : tuneWeight m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [tuneWeight_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)]
  rw [keyc, keyd, h3, ← hdi]
  ring

private theorem tuneMonomial_eq_mul_of_succ {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    tuneMonomial A J m d = derivIdealIter A i J * tuneMonomial A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have keyd : tuneMonomial A J m d
      = derivIdealIter A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ d j := by
    rw [tuneMonomial_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => derivIdealIter A j J ^ d j) hmem).symm
  have keyc : tuneMonomial A J m c
      = derivIdealIter A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ c j := by
    rw [tuneMonomial_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => derivIdealIter A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)]
  rw [keyd, keyc, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem derivIdealIter_succ_mul_tuneMonomial_le {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ tuneWeight m c) :
    derivIdealIter A (i + 1) J * tuneMonomial A J m d ≤ tunedIdeal A J m s := by
  have hw : tuneWeight m c = tuneWeight m d + (m - i) :=
    tuneWeight_eq_add_of_succ m i hi c d hne hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | hge
  · have hmono : tuneMonomial A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = derivIdealIter A (i + 1) J * tuneMonomial A J m d :=
      tuneMonomial_eq_mul_of_succ J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : tuneWeight m (fun j => if j = i + 1 then d j + 1 else d j)
        = tuneWeight m d + (m - (i + 1)) :=
      tuneWeight_eq_add_of_succ m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (tuneMonomial_le_tunedIdeal A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : derivIdealIter A (i + 1) J * tuneMonomial A J m d ≤ tuneMonomial A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (tuneMonomial_le_tunedIdeal A J m s d ?_)
    omega

private theorem mul_derivIdeal_prod_le {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (derivIdealIter A (i + 1) J *
          ∏ j ∈ Finset.range n, derivIdealIter A j J ^ d j) ≤ T) →
      B * derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, derivIdeal_one_eq_one, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (derivIdeal_mul_le A _ _)) ?_
      refine mul_sup_le B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, derivIdeal_one_eq_one, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have hq1 : (∏ j ∈ Finset.range n, derivIdealIter A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have hq2 : derivIdealIter A n J ^ (if n = n then e else c n)
              = derivIdealIter A n J ^ e := by simp
          have hprod : (∏ j ∈ Finset.range (n + 1),
                derivIdealIter A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) *
                derivIdealIter A n J ^ e := by
            rw [Finset.prod_range_succ, hq1, hq2]
          have hd : B * (derivIdealIter A (n + 1) J *
              ((∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) *
                derivIdealIter A n J ^ e)) ≤ T := by
            rw [← hprod]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have hstep : derivIdeal A (derivIdealIter A n J ^ c n)
              ≤ derivIdealIter A n J ^ e * derivIdealIter A (n + 1) J := by
            rw [he, derivIdealIter_succ]
            exact derivIdeal_pow_succ_le A (derivIdealIter A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl hstep)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (derivIdealIter A n J ^ c n *
            derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j))
            = (B * derivIdealIter A n J ^ c n) *
              derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * derivIdealIter A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d hne hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d hne hdi
          rw [Finset.prod_range_succ, hne n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem derivIdeal_tunedIdeal_succ_le (J : Ideal S) (m s : ℕ) :
    derivIdeal k (tunedIdeal k J m (s + 1)) ≤ tunedIdeal k J m s := by
  rw [tunedIdeal_def k J m (s + 1)]
  refine (derivIdeal_iSup_le k _).trans (iSup_le ?_)
  intro c
  refine (derivIdeal_iSup_le k _).trans (iSup_le ?_)
  intro hc
  rw [tuneMonomial_def]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine mul_derivIdeal_prod_le J (tunedIdeal k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact tuneMonomial_le_tunedIdeal k J m s c (by omega)
  · intro i hi d hne hdi
    rw [one_mul]
    exact derivIdealIter_succ_mul_tuneMonomial_le J m s i hi c d hne hdi hc

theorem derivIdealIter_tunedIdeal_le (J : Ideal S) (m s j : ℕ) :
    derivIdealIter k j (tunedIdeal k J m s) ≤ tunedIdeal k J m (s - j) := by
  induction j with
  | zero =>
      simp only [derivIdealIter_zero, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [derivIdealIter_succ]
      refine le_trans (derivIdeal_mono k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, tunedIdeal_zero]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact derivIdeal_tunedIdeal_succ_le k J m t

theorem tunedIdeal_balanced (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    derivIdealIter k (s - 1) (tunedIdeal k J m s) * derivIdeal k (tunedIdeal k J m s) ≤
      tunedIdeal k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : derivIdealIter k (s - 1) (tunedIdeal k J m s) ≤ tunedIdeal k J m 1 := by
    have h := derivIdealIter_tunedIdeal_le k J m s (s - 1)
    rwa [hss] at h
  have h2 : derivIdeal k (tunedIdeal k J m s) ≤ tunedIdeal k J m (s - 1) := by
    have h := derivIdealIter_tunedIdeal_le k J m s 1
    rwa [derivIdealIter_one] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := tunedIdeal_mul_le k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem exists_ne_zero_of_one_le_tuneWeight {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ tuneWeight m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : tuneWeight m c = 0 := by
    rw [tuneWeight_def]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem tunedIdeal_one_le (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    tunedIdeal k J m 1 ≤ derivIdealIter k (m - 1) J := by
  rw [tunedIdeal_le_iff]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := exists_ne_zero_of_one_le_tuneWeight hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (derivIdealIter_le_of_le k hjm J)
  have hsplit : derivIdealIter k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, derivIdealIter k x J ^ c x =
      ∏ x ∈ Finset.range m, derivIdealIter k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => derivIdealIter k x J ^ c x) hj
  rw [tuneMonomial_def, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem mul_tunedIdeal_le_iff (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * tunedIdeal k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ tuneWeight m c → I * tuneMonomial k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (tuneMonomial_le_tunedIdeal k J m s c hc)) h
  · intro h
    rw [tunedIdeal_def, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem span_pow_mul_tuneMonomial_le (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ derivIdealIter k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * tuneMonomial k J m c ≤ tunedIdeal k J m (tuneWeight m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hspan : Ideal.span {x ^ n} ≤ tuneMonomial k J m (n • Pi.single (m - 1) 1) := by
    rw [← tuneMonomial_pow, tuneMonomial_single k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono hspan le_rfl) ?_
  rw [tuneMonomial_mul]
  refine tuneMonomial_le_tunedIdeal k J m _ _ ?_
  rw [tuneWeight_add, tuneWeight_nsmul, tuneWeight_single m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem span_pow_mul_tunedIdeal_le (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ derivIdealIter k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * tunedIdeal k J m t ≤ tunedIdeal k J m (t + n) := by
  rw [mul_tunedIdeal_le_iff]
  intro c hc
  refine le_trans (span_pow_mul_tuneMonomial_le k J m hm hx n c) ?_
  exact tunedIdeal_antitone k J m (Nat.add_le_add_right hc n)

private theorem derivIdealIter_le_tunedIdeal_sub (J : Ideal S) (m i : ℕ) :
    derivIdealIter k i J ≤ tunedIdeal k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := tuneMonomial_le_tunedIdeal k J m (m - i) (Pi.single i 1)
      (tuneWeight_single m i hi).ge
    rwa [tuneMonomial_single k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, tunedIdeal_zero]
    exact le_top

private theorem derivIdeal_tuneMonomial_le_of_eq_zero (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (hzero : ∀ j ∈ Finset.range m, c j = 0) :
    derivIdeal k (tuneMonomial k J m c) ≤ tunedIdeal k J m (tuneWeight m c - 1) := by
  have hw : tuneWeight m c = 0 := by
    rw [tuneWeight_def]
    exact Finset.sum_eq_zero fun j hj => by simp [hzero j hj]
  have h01 : tuneWeight m c - 1 = 0 := by omega
  rw [h01, tunedIdeal_zero]
  exact le_top

private theorem tuneMonomial_eq_mul_ite (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    tuneMonomial k J m c
      = derivIdealIter k i J * tuneMonomial k J m (fun j => if j = i then n else c j) := by
  have hsplit1 : derivIdealIter k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, derivIdealIter k x J ^ c x
      = ∏ x ∈ Finset.range m, derivIdealIter k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => derivIdealIter k x J ^ c x) hi
  have hsplit2 : derivIdealIter k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, derivIdealIter k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, derivIdealIter k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => derivIdealIter k x J ^ (if x = i then n else c x)) hi
  have hcongr : ∏ x ∈ (Finset.range m).erase i,
        derivIdealIter k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, derivIdealIter k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [tuneMonomial_def, tuneMonomial_def, ← hsplit1, ← hsplit2, hcongr, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem tuneWeight_eq_add_ite (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    tuneWeight m c = (m - i) + tuneWeight m (fun j => if j = i then n else c j) := by
  have hsplit1 : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have hsplit2 : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have hcongr : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [tuneWeight_def, tuneWeight_def, ← hsplit1, ← hsplit2, hcongr, hif, hn]
  generalize m - i = a
  ring

private theorem sum_eq_sum_ite_add_one (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have hsplit1 : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have hsplit2 : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have hcongr : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← hsplit1, ← hsplit2, hcongr, hif, hn]
  exact add_right_comm n 1 _

private theorem derivIdeal_tuneMonomial_le_step (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : tuneMonomial k J m c = derivIdealIter k i J * tuneMonomial k J m d)
    (hW : tuneWeight m c = (m - i) + tuneWeight m d)
    (hd : derivIdeal k (tuneMonomial k J m d) ≤ tunedIdeal k J m (tuneWeight m d - 1)) :
    derivIdeal k (tuneMonomial k J m c) ≤ tunedIdeal k J m (tuneWeight m c - 1) := by
  have him : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (derivIdeal_mul_le k (derivIdealIter k i J) (tuneMonomial k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (derivIdealIter_le_tunedIdeal_sub k J m i) hd) ?_
    refine le_trans (tunedIdeal_mul_le k J m (m - i) (tuneWeight m d - 1)) ?_
    exact tunedIdeal_antitone k J m (by omega)
  · rw [← derivIdealIter_succ k i J]
    refine le_trans (Ideal.mul_mono
      (tuneMonomial_le_tunedIdeal k J m (tuneWeight m d) d le_rfl)
      (derivIdealIter_le_tunedIdeal_sub k J m (i + 1))) ?_
    refine le_trans (tunedIdeal_mul_le k J m (tuneWeight m d) (m - (i + 1))) ?_
    exact tunedIdeal_antitone k J m (by omega)

private theorem derivIdeal_tuneMonomial_le_of_sum_le (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      derivIdeal k (tuneMonomial k J m c) ≤ tunedIdeal k J m (tuneWeight m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine derivIdeal_tuneMonomial_le_of_eq_zero k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases hzero : ∀ j ∈ Finset.range m, c j = 0
      · exact derivIdeal_tuneMonomial_le_of_eq_zero k J m c hzero
      · push Not at hzero
        obtain ⟨i, hi, hci⟩ := hzero
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := sum_eq_sum_ite_add_one m i n c hi hn
          omega
        exact derivIdeal_tuneMonomial_le_step k J m i c (fun j => if j = i then n else c j) hi
          (tuneMonomial_eq_mul_ite k J m i n c hi hn)
          (tuneWeight_eq_add_ite m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem derivIdeal_tuneMonomial_le (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    derivIdeal k (tuneMonomial k J m c) ≤ tunedIdeal k J m (tuneWeight m c - 1) := by
  exact derivIdeal_tuneMonomial_le_of_sum_le k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem mem_of_natCast_add_one_mul_mem {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have hmap : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← hmap, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem pow_mul_mem_tunedIdeal (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ derivIdealIter R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ derivIdealIter R n (tunedIdeal R J m s)) :
    x ^ p * g ∈ tunedIdeal R J m ((s - n) + p) := by
  have hg' : g ∈ tunedIdeal R J m (s - n) := derivIdealIter_tunedIdeal_le R J m s n hg
  exact span_pow_mul_tunedIdeal_le R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem pow_mul_mem_derivIdeal_tunedIdeal_succ (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ derivIdealIter R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ derivIdealIter R n (tunedIdeal R J m s) →
      x ^ n * g ∈ derivIdeal R (tunedIdeal R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ tunedIdeal R J m ((s - n) + n) :=
        pow_mul_mem_tunedIdeal R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact le_derivIdeal R _ (tunedIdeal_antitone R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ tunedIdeal R J m ((s - n) + (n + 1)) :=
        pow_mul_mem_tunedIdeal R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ tunedIdeal R J m (s + 1) :=
        tunedIdeal_antitone R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ derivIdeal R (tunedIdeal R J m (s + 1)) :=
        derivation_apply_mem_derivIdeal R (tunedIdeal R J m (s + 1)) δ h3
      have h5 : δ g ∈ derivIdealIter R (n + 1) (tunedIdeal R J m s) := by
        rw [derivIdealIter_succ]
        exact derivation_apply_mem_derivIdeal R (derivIdealIter R n (tunedIdeal R J m s)) δ hg
      have h6 : x ^ (n + 1) * δ g ∈ derivIdeal R (tunedIdeal R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have hd1 : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have hpow := δ.leibniz_pow x (n + 1)
        rw [hδ] at hpow
        simpa using hpow
      have hkey : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, hd1]
        simp only [smul_eq_mul]
        ring
      refine mem_of_natCast_add_one_mul_mem n (derivIdeal R (tunedIdeal R J m (s + 1)))
        (x ^ n * g) ?_
      rw [hkey]
      exact Submodule.sub_mem _ h4 h6

theorem tunedIdeal_le_derivIdeal_tunedIdeal_succ (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ derivIdealIter k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    tunedIdeal k J m s ≤ derivIdeal k (tunedIdeal k J m (s + 1)) := by
  intro g hg
  have h := pow_mul_mem_derivIdeal_tunedIdeal_succ k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [derivIdealIter_zero]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem tunedIdeal_le_derivIdealIter_tunedIdeal_add (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ derivIdealIter k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    tunedIdeal k J m t ≤ derivIdealIter k j (tunedIdeal k J m (t + j)) := by
  induction j with
  | zero =>
      have h : derivIdealIter k 0 (tunedIdeal k J m (t + 0)) = tunedIdeal k J m t := by
        rw [Nat.add_zero, derivIdealIter_zero]
      exact h.ge
  | succ j ih =>
      have h1 : tunedIdeal k J m (t + j) ≤ derivIdeal k (tunedIdeal k J m (t + j + 1)) :=
        tunedIdeal_le_derivIdeal_tunedIdeal_succ k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, derivIdealIter_add, derivIdealIter_one]
      exact le_trans ih (derivIdealIter_mono k j h1)

theorem derivIdealIter_tunedIdeal_eq (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ derivIdealIter k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    derivIdealIter k (s - 1) (tunedIdeal k J m s) = derivIdealIter k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := derivIdealIter_tunedIdeal_le k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (tunedIdeal_one_le k J m hm)
  · have hw : (1 : ℕ) ≤ tuneWeight m (Pi.single (m - 1) 1) := by
      rw [tuneWeight_single m (m - 1) hmem]
      omega
    have h1 := tuneMonomial_le_tunedIdeal k J m 1 (Pi.single (m - 1) 1) hw
    rw [tuneMonomial_single k J m (m - 1) hmem] at h1
    have h2 := tunedIdeal_le_derivIdealIter_tunedIdeal_add k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end Tuning

end Hironaka
