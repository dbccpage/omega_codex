import Mathlib
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.F8R_O
variable {K : Type} [NormedField K]

structure Good (R : Subring K) (π : K) : Prop where
  compl : IsComplete (R : Set K)
  le_one : ∀ x ∈ R, ‖x‖ ≤ 1
  mem : π ∈ R
  pos : 0 < ‖π‖
  lt_one : ‖π‖ < 1
  inv : ∀ x ∈ R, ‖x‖ = 1 → x⁻¹ ∈ R
  div : ∀ x ∈ R, ‖x‖ < 1 → x / π ∈ R

variable {R : Subring K} {π : K}

theorem Good.ne (h : Good R π) : π ≠ 0 := norm_pos_iff.1 h.pos

theorem Good.le_pi (h : Good R π) {x : K} (hx : x ∈ R) (h1 : ‖x‖ < 1) : ‖x‖ ≤ ‖π‖ := by
  have := h.le_one _ (h.div x hx h1)
  rwa [norm_div, div_le_one h.pos] at this

theorem Good.div_pow (h : Good R π) {x : K} (hx : x ∈ R) :
    ∀ n : ℕ, ‖x‖ ≤ ‖π‖ ^ n → x / π ^ n ∈ R := by
  intro n
  induction n with
  | zero => intro _; simpa using hx
  | succ n ih =>
    intro hn
    have h1 := ih (hn.trans (pow_le_pow_of_le_one h.pos.le h.lt_one.le n.le_succ))
    have h2 := h.div _ h1 (by
      rw [norm_div, norm_pow, div_lt_one (pow_pos h.pos n)]
      exact hn.trans_lt (pow_lt_pow_right_of_lt_one₀ h.pos h.lt_one n.lt_succ_self))
    rwa [pow_succ, ← div_div]

theorem Good.isUnit_iff (h : Good R π) (o : R) : IsUnit o ↔ ‖(o : K)‖ = 1 := by
  refine ⟨fun hu => ?_, fun ho => ?_⟩
  · obtain ⟨b, hb⟩ := hu.exists_right_inv
    have e : ‖(o : K)‖ * ‖(b : K)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hb, Subring.coe_one, norm_one]
    nlinarith [h.le_one _ o.2, h.le_one _ b.2, norm_nonneg (o : K), norm_nonneg (b : K)]
  · refine .of_mul_eq_one ⟨_, h.inv _ o.2 ho⟩ (Subtype.ext ?_)
    simpa using mul_inv_cancel₀ (show (o : K) ≠ 0 by intro e; simp [e] at ho)

theorem Good.mem_pow (h : Good R π) (n : ℕ) (o : R) :
    o ∈ Ideal.span {(⟨π, h.mem⟩ : R)} ^ n ↔ ‖(o : K)‖ ≤ ‖π‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨?_, fun ho => ⟨⟨_, h.div_pow o.2 n ho⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨b, rfl⟩
    simpa using mul_le_of_le_one_right (pow_nonneg h.pos.le n) (h.le_one _ b.2)
  · simp [mul_div_cancel₀ _ (pow_ne_zero n h.ne)]

theorem Good.irreducible (h : Good R π) : Irreducible (⟨π, h.mem⟩ : R) := by
  refine ⟨fun hu => h.lt_one.ne ((h.isUnit_iff _).1 hu), fun a b e => ?_⟩
  rw [h.isUnit_iff, h.isUnit_iff]
  by_contra hc
  push Not at hc
  have ha := h.le_pi a.2 (lt_of_le_of_ne (h.le_one _ a.2) hc.1)
  have hb := lt_of_le_of_ne (h.le_one _ b.2) hc.2
  have e' : ‖π‖ = ‖(a : K)‖ * ‖(b : K)‖ := by rw [← norm_mul, ← Subring.coe_mul, ← e]
  nlinarith [h.pos, norm_nonneg (a : K), norm_nonneg (b : K)]

theorem Good.hasUnitMulPowIrreducibleFactorization_of_good (h : Good R π) : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization R := by
  refine ⟨⟨π, h.mem⟩, h.irreducible, fun {o} ho => ?_⟩
  have hp : 0 < ‖(o : K)‖ := norm_pos_iff.2 fun e => ho (Subtype.ext e)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp h.lt_one
  have key : ∀ n, ∀ x : R, ‖π‖ ^ n < ‖(x : K)‖ → ∃ k : ℕ, Associated ((⟨π, h.mem⟩ : R) ^ k) x := by
    intro n
    induction n with
    | zero => intro x hx; rw [pow_zero] at hx; exact absurd hx (h.le_one _ x.2).not_gt
    | succ n ih =>
      intro x hx
      rcases (h.le_one _ x.2).eq_or_lt with e | e
      · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.2 ((h.isUnit_iff x).2 e)).symm⟩
      · obtain ⟨k, hk⟩ := ih ⟨_, h.div _ x.2 e⟩ (by
          simp only [norm_div]; rwa [lt_div_iff₀ h.pos, ← pow_succ])
        refine ⟨k + 1, ?_⟩
        have ex : x = (⟨π, h.mem⟩ : R) * ⟨_, h.div _ x.2 e⟩ := Subtype.ext (by simp [mul_div_cancel₀ _ h.ne])
        rw [ex, pow_succ']
        exact hk.mul_left _
  exact key N o hN

theorem Good.isDiscreteValuationRing_of_good (h : Good R π) : IsDiscreteValuationRing R :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization h.hasUnitMulPowIrreducibleFactorization_of_good

theorem Good.maximalIdeal_eq (h : Good R π) [IsLocalRing R] :
    IsLocalRing.maximalIdeal R = Ideal.span {(⟨π, h.mem⟩ : R)} := by
  ext o
  have := h.mem_pow 1 o
  rw [pow_one, pow_one] at this
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h.isUnit_iff, this]
  exact ⟨fun e => h.le_pi o.2 (lt_of_le_of_ne (h.le_one _ o.2) e), fun e => (e.trans_lt h.lt_one).ne⟩

theorem Good.adic [IsUltrametricDist K] (h : Good R π) :
    IsAdicComplete (Ideal.span {(⟨π, h.mem⟩ : R)}) R where
  haus' x hx := by
    have hn : ∀ n, ‖(x : K)‖ ≤ ‖π‖ ^ n := fun n => (h.mem_pow n x).1 (by simpa [SModEq.zero] using hx n)
    exact Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.lt_one) hn))
  prec' f hf := by
    have hd : ∀ {m n}, m ≤ n → ‖(f m : K) - f n‖ ≤ ‖π‖ ^ m := fun {m n} hmn => by
      have := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, h.mem_pow] at this
      simpa using this
    have hc : CauchySeq fun n => (f n : K) := cauchySeq_of_le_geometric ‖π‖ 1 h.lt_one fun n => by
      rw [dist_eq_norm, one_mul]; exact hd n.le_succ
    obtain ⟨L, hL, hlim⟩ := cauchySeq_tendsto_of_isComplete h.compl (fun n => (f n).2) hc
    refine ⟨⟨L, hL⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, h.mem_pow, AddSubgroupClass.coe_sub]
    exact le_of_tendsto (((tendsto_const_nhds (x := (f n : K))).sub hlim).norm)
      (eventually_atTop.2 ⟨n, fun m hm => hd hm⟩)

def IsTeichmuellerElement (p : ℕ) (t : K) : Prop := t = 0 ∨ ∃ m : ℕ, Nat.Coprime m p ∧ t ^ m = 1

theorem IsTeichmuellerElement.mul {p : ℕ} {s t : K} (hs : IsTeichmuellerElement p s) (ht : IsTeichmuellerElement p t) : IsTeichmuellerElement p (s * t) := by
  rcases hs with rfl | ⟨m, hm, hs⟩
  · left; simp
  rcases ht with rfl | ⟨k, hk, ht⟩
  · left; simp
  exact .inr ⟨m * k, hm.mul_left hk, by rw [mul_pow, pow_mul, hs, mul_comm m, pow_mul, ht]; simp⟩

theorem IsTeichmuellerElement.neg {p : ℕ} (hp : p.Coprime 2) {t : K} (ht : IsTeichmuellerElement p t) : IsTeichmuellerElement p (-t) := by
  rcases ht with rfl | ⟨m, hm, h⟩
  · left; simp
  exact .inr ⟨m * 2, hm.mul_left hp.symm, by rw [pow_mul', neg_sq, ← pow_mul', pow_mul, h, one_pow]⟩

theorem IsTeichmuellerElement.norm_eq {p : ℕ} (hp : p.Prime) {t : K} (ht : IsTeichmuellerElement p t) (h0 : t ≠ 0) : ‖t‖ = 1 := by
  obtain ⟨m, hm, h⟩ := ht.resolve_left h0
  have hm0 : m ≠ 0 := by rintro rfl; exact hp.ne_one (by simpa using hm)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) hm0).1 (by rw [← norm_pow, h, norm_one])

theorem dvd_pow_sub_pow {A : Type} [CommRing A] {π a b : A} {q : ℕ} (hq : π ∣ (q : A)) {k : ℕ} (hk : k ≠ 0)
    (h : π ^ k ∣ a - b) : π ^ (k + 1) ∣ a ^ q - b ^ q := by
  rw [← geom_sum₂_mul, pow_succ']
  exact mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub ((dvd_pow_self π hk).trans h)).2 (hq.mul_right _)) h

theorem teich {p f : ℕ} (hp : p.Prime) (hf : f ≠ 0) (hR : IsComplete (R : Set K)) (hR1 : ∀ x ∈ R, ‖x‖ ≤ 1)
    (π : R) (h0 : (π : K) ≠ 0) (hπ : ‖(π : K)‖ < 1) (hd : π ∣ (p : R)) (u : R) (hu : π ∣ u ^ p ^ f - u) :
    ∃ t : R, IsTeichmuellerElement p (t : K) ∧ π ∣ u - t := by
  have hq : π ∣ ((p ^ f : ℕ) : R) := by rw [Nat.cast_pow]; exact hd.trans (dvd_pow_self _ hf)
  generalize hqe : p ^ f = q at hq hu
  have step : ∀ n, π ^ (n + 1) ∣ u ^ q ^ (n + 1) - u ^ q ^ n := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      have := dvd_pow_sub_pow hq n.succ_ne_zero ih
      rwa [← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ] at this
  have hnorm : ∀ n, dist ((u : K) ^ q ^ n) ((u : K) ^ q ^ (n + 1)) ≤ 1 * ‖(π : K)‖ ^ n := fun n => by
    obtain ⟨c, hc⟩ := step n
    rw [dist_comm, dist_eq_norm, one_mul, show (u : K) ^ q ^ (n + 1) - (u : K) ^ q ^ n = (π : K) ^ (n + 1) * c by
      simpa using congrArg Subtype.val hc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hR1 _ c.2)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hπ.le n.le_succ)
  obtain ⟨L, hL, hlim⟩ := cauchySeq_tendsto_of_isComplete hR (fun n => pow_mem u.2 _)
    (cauchySeq_of_le_geometric _ 1 hπ hnorm)
  have hLq : L ^ q = L := tendsto_nhds_unique ((hlim.pow q).congr fun n => by simp [← pow_mul, ← pow_succ])
    (hlim.comp (tendsto_add_atTop_nat 1))
  refine ⟨⟨L, hL⟩, ?_, ?_⟩
  · rcases eq_or_ne L 0 with e | e
    · exact .inl e
    · have h1 : 1 ≤ q := hqe ▸ Nat.one_le_pow _ _ hp.pos
      refine .inr ⟨q - 1, ?_, mul_right_cancel₀ e ?_⟩
      · refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hp.ne_one (Nat.dvd_one.1 ?_)).symm
        have := Nat.dvd_sub (hqe ▸ dvd_pow_self p hf) h
        rwa [Nat.sub_sub_self h1] at this
      · rw [one_mul, ← pow_succ, Nat.sub_add_cancel h1]; exact hLq
  · have hall : ∀ n, π ∣ u - u ^ q ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have := dvd_sub ih ((dvd_pow_self π n.succ_ne_zero).trans (step n))
        rwa [sub_sub, add_sub_cancel] at this
    have hm : ((u : K) - L) / π ∈ R := by
      refine hR.isClosed.mem_of_tendsto (((tendsto_const_nhds (x := (u : K))).sub hlim).div_const (π : K)) (.of_forall fun n => ?_)
      obtain ⟨c, hc⟩ := hall n
      rw [show (u : K) - (u : K) ^ q ^ n = π * c by simpa using congrArg Subtype.val hc, mul_div_cancel_left₀ _ h0]
      exact c.2
    exact ⟨⟨_, hm⟩, Subtype.ext (by simp [mul_div_cancel₀ _ h0])⟩

end ArtinGaloisProofs.F8R_O
