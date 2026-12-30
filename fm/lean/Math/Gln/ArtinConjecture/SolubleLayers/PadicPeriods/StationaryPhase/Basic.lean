import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Defs

open Filter Topology
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase
noncomputable section

section ultra
variable {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {a b c : V} {r : ℝ}
theorem norm_add_le_of_le_ultrametric₄ (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
theorem norm_sub_le_of_le_ultrametric₂ (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_ultrametric₄ ha (by rwa [norm_neg])
theorem norm_sub_le_trans_ultrametric₂ (ha : ‖a - b‖ ≤ r) (hb : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by simpa using norm_add_le_of_le_ultrametric₄ ha hb
theorem nle (ha : ‖a - b‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a‖ ≤ r := by simpa using norm_add_le_of_le_ultrametric₄ ha hb
theorem neq (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
theorem norm_sum_le_of_le_ultrametric {ι : Type} {s : Finset ι} {x : ι → V} (h0 : 0 ≤ r) (h : ∀ i ∈ s, ‖x i‖ ≤ r) : ‖∑ i ∈ s, x i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h
end ultra

section ring
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {a b a' b' : R} {r : ℝ}
theorem nmul (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by simpa using norm_mul_le_of_le ha hb
theorem nmul' (hb : ‖b‖ ≤ r) (ha : ‖a‖ ≤ 1) : ‖b * a‖ ≤ r := mul_comm a b ▸ nmul ha hb
theorem npow (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ha)
theorem norm_mul_sub_mul_le (ha : ‖a‖ ≤ 1) (hb : ‖b'‖ ≤ 1) (h : ‖a - a'‖ ≤ r) (h' : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
  exact norm_add_le_of_le_ultrametric₄ (nmul ha h') (nmul hb h)
theorem norm_pow_sub_pow_le₂ (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact norm_mul_sub_mul_le (npow ha n) hb ih le_rfl
theorem nprod {ι : Type} (s : Finset ι) {x : ι → R} (h0 : 0 ≤ r) (h : ∀ i ∈ s, ‖x i‖ ≤ 1 ∧ ‖x i - 1‖ ≤ r) :
    ‖∏ i ∈ s, x i‖ ≤ 1 ∧ ‖∏ i ∈ s, x i - 1‖ ≤ r :=
  Finset.prod_induction x (fun a => ‖a‖ ≤ 1 ∧ ‖a - 1‖ ≤ r)
    (fun a b ha hb => ⟨nmul ha.1 hb.1, by simpa using norm_mul_sub_mul_le ha.1 norm_one.le ha.2 hb.2⟩) (by simpa) h

theorem norm_pow_p_sub {p : ℕ} (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h1 : ‖(p : R)‖ ≤ r)
    (h2 : ‖a - b‖ ^ (p - 1) ≤ r) : ‖a ^ p - b ^ p‖ ≤ r * ‖a - b‖ := by
  have e := add_pow_prime_eq hp (a - b) b
  rw [sub_add_cancel] at e
  rw [e, add_right_comm, add_sub_cancel_right]
  refine norm_add_le_of_le_ultrametric₄ ((norm_pow_le _ _).trans ?_) (nmul' (nmul' (norm_mul_le_of_le h1 le_rfl) hb) ?_)
  · rw [← pow_sub_one_mul hp.ne_zero]; gcongr
  · exact norm_sum_le_of_le_ultrametric zero_le_one fun i _ => nmul (nmul (npow (norm_sub_le_of_le_ultrametric₂ ha hb) _) (npow hb _))
      (IsUltrametricDist.norm_natCast_le_one _ _)
end ring

variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p]

theorem pQ : (p : ℚ) ≠ 0 := mod_cast hp.1.ne_zero
theorem pR : (1 : ℝ) < p := mod_cast hp.1.one_lt
theorem pR0 : (0 : ℝ) < p := mod_cast hp.1.pos

@[simp] theorem frobenius_frobenius (l m : ℤ) (x : T) : frobeniusZPow p l (frobeniusZPow p m x) = frobeniusZPow p (l + m) x := by
  unfold frobeniusZPow; rw [zpow_add]; rfl
@[simp] theorem frobeniusIterate_zero (x : T) : frobeniusZPow p 0 x = x := rfl
theorem frobenius_one_eq_pow (x : T) : frobeniusZPow p 1 x = x ^ p := by simp [frobeniusZPow, frobenius_def]
theorem frobeniusIterate_natCast (n : ℕ) (x : T) : frobeniusZPow p n x = x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_comm, ← frobenius_frobenius, ih, frobenius_one_eq_pow, pow_succ, pow_mul]
theorem frobenius_pow_prime_pow (l : ℤ) (n : ℕ) (x : T) : frobeniusZPow p l x ^ p ^ n = frobeniusZPow p (n + l) x := by rw [← frobeniusIterate_natCast, frobenius_frobenius]
theorem norm_frobeniusIterate (l : ℤ) (x : T) : ‖frobeniusZPow p l x‖ = ‖x‖ ^ ((p : ℝ) ^ l) := by
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [frobeniusIterate_natCast, norm_pow]; norm_cast
  · have : ‖x‖ = ‖frobeniusZPow p (-n) x‖ ^ p ^ n := by rw [← norm_pow, frobenius_pow_prime_pow]; simp
    rw [this, zpow_neg, zpow_natCast, ← Nat.cast_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)]

theorem frobeniusIterate_zpow_eq (x : T) {m l m' l' : ℤ} (h : (m : ℚ) * p ^ l = m' * p ^ l') :
    frobeniusZPow p l x ^ m = frobeniusZPow p l' x ^ m' := by
  wlog hl : l ≤ l' generalizing m l m' l'
  · exact (this h.symm (by omega)).symm
  obtain ⟨n, rfl⟩ := Int.le.dest hl
  have : (m : ℚ) = p ^ n * m' := mul_right_cancel₀ (zpow_ne_zero l (pQ (p := p))) (by
    rw [h, zpow_add₀ pQ, zpow_natCast]; ring)
  have : m = (p ^ n : ℕ) * m' := mod_cast this
  rw [this, zpow_mul, zpow_natCast, frobenius_pow_prime_pow, add_comm]

theorem fracPow_eq_frobenius_zpow (x : T) {α : IntAwayPrime p} {m l : ℤ} (h : (α : ℚ) = m * p ^ l) : pw x α = frobeniusZPow p l x ^ m := by
  refine frobeniusIterate_zpow_eq x ?_
  rw [← α.2.choose_spec.choose_spec, ← h, zpow_neg, zpow_natCast, mul_inv_cancel_right₀ (pow_ne_zero _ pQ)]

theorem ex_rep (α : IntAwayPrime p) : ∀ᶠ l in atBot, ∃ m : ℤ, (α : ℚ) = m * p ^ (l : ℤ) := by
  obtain ⟨n, m, h⟩ := α.2
  filter_upwards [eventually_le_atBot (-(n : ℤ))] with l hl
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = -((n + k : ℕ) : ℤ) := ⟨(-n - l).toNat, by omega⟩
  refine ⟨m * p ^ k, ?_⟩
  have := pQ (p := p)
  rw [zpow_neg, zpow_natCast, pow_add]; push_cast; rw [← h]; field_simp

variable (p) in
def ppow (l : ℤ) : IntAwayPrime p := ⟨p ^ l, (-l).toNat, p ^ l.toNat, by
  push_cast; rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pQ]; congr 1; omega⟩
@[simp] theorem coe_ppow (l : ℤ) : (ppow p l : ℚ) = p ^ l := rfl
theorem ppow_pos (l : ℤ) : 0 < ppow p l := zpow_pos (a := (p : ℚ)) (mod_cast hp.1.pos) l

@[simp] theorem fracPow_intCast₂ (x : T) (m : ℤ) : pw x (m : IntAwayPrime p) = x ^ m := fracPow_eq_frobenius_zpow x (l := 0) (by simp)
@[simp] theorem fracPow_zero (x : T) : pw x (0 : IntAwayPrime p) = 1 := by simpa using fracPow_intCast₂ (p := p) x 0
@[simp] theorem fracPow_one (x : T) : pw x (1 : IntAwayPrime p) = x := by simpa using fracPow_intCast₂ (p := p) x 1
@[simp] theorem one_fracPow (α : IntAwayPrime p) : pw (1 : T) α = 1 := by simp [pw]
theorem mul_fracPow (x y : T) (α : IntAwayPrime p) : pw (x * y) α = pw x α * pw y α := by simp [pw, mul_zpow]
theorem fracPow_ne_zero {x : T} (h : x ≠ 0) (α : IntAwayPrime p) : pw x α ≠ 0 := zpow_ne_zero _ (by simpa)
theorem fracPow_add {x : T} (h : x ≠ 0) (α β : IntAwayPrime p) : pw x (α + β) = pw x α * pw x β := by
  obtain ⟨l, ⟨m, a⟩, n, b⟩ := ((ex_rep α).and (ex_rep β)).exists
  rw [fracPow_eq_frobenius_zpow x a, fracPow_eq_frobenius_zpow x b, ← zpow_add₀ (by simpa)]
  exact fracPow_eq_frobenius_zpow x (by push_cast; rw [a, b]; ring)
theorem fracPow_neg (x : T) (α : IntAwayPrime p) : pw x (-α) = (pw x α)⁻¹ := by
  obtain ⟨l, m, a⟩ := (ex_rep α).exists
  rw [fracPow_eq_frobenius_zpow x a, ← zpow_neg]
  exact fracPow_eq_frobenius_zpow x (by simp [a])
theorem frobeniusIterate_fractionalPow (x : T) (k : ℤ) (α : IntAwayPrime p) : frobeniusZPow p k (pw x α) = pw x (ppow p k * α) := by
  obtain ⟨l, m, a⟩ := (ex_rep α).exists
  rw [fracPow_eq_frobenius_zpow x a, map_zpow₀, frobenius_frobenius]
  exact (fracPow_eq_frobenius_zpow x (by push_cast; rw [a, coe_ppow, zpow_add₀ pQ]; ring)).symm
theorem fractionalPow_primePow (x : T) (k : ℤ) : pw x (ppow p k) = frobeniusZPow p k x := by simpa using (frobeniusIterate_fractionalPow (p := p) x k 1).symm
theorem norm_fracPow (x : T) (α : IntAwayPrime p) : ‖pw x α‖ = ‖x‖ ^ ((α : ℚ) : ℝ) := by
  obtain ⟨l, m, a⟩ := (ex_rep α).exists
  rw [fracPow_eq_frobenius_zpow x a, norm_zpow, norm_frobeniusIterate, a, ← Real.rpow_intCast _ m, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  push_cast; rfl

section mon
variable {d : Type} [Fintype d] {x y : d → T}
@[simp] theorem mon_zero : mon x (0 : d → IntAwayPrime p) = 1 := by simp [mon]
theorem mon_add (h : ∀ i, x i ≠ 0) (α β : d → IntAwayPrime p) : mon x (α + β) = mon x α * mon x β := by
  simp [mon, fracPow_add (h _), Finset.prod_mul_distrib]
theorem mon_neg (α : d → IntAwayPrime p) : mon x (-α) = (mon x α)⁻¹ := by simp [mon, fracPow_neg]
theorem mul_mon (α : d → IntAwayPrime p) : mon (fun i => x i * y i) α = mon x α * mon y α := by
  simp [mon, mul_fracPow, Finset.prod_mul_distrib]
theorem mon_ne (h : ∀ i, x i ≠ 0) (α : d → IntAwayPrime p) : mon x α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => fracPow_ne_zero (h i) _
theorem norm_mon (α : d → IntAwayPrime p) : ‖mon x α‖ = ∏ i, ‖x i‖ ^ ((α i : ℚ) : ℝ) := by simp [mon, norm_fracPow]
theorem mon_single [DecidableEq d] (i : d) (a : IntAwayPrime p) : mon x (Pi.single i a) = pw (x i) a := by
  rw [mon, Fintype.prod_eq_single i fun j h => by simp [h]]; simp
end mon

variable (p T) in
def Teich.id : Teich p T T where
  tm := .id T
  e := 1
  e_pos := one_pos
  normTeichmuller₂ := by simp
  ε := 1 / 2
  ε_pos := by norm_num
  ε_lt := by norm_num
  norm_p := by simp
  add x y := by simp

@[simp] theorem Teich.id_teichmuller_apply (x : T) : (Teich.id p T).tm x = x := rfl

variable [IsUltrametricDist T]

theorem none {w : T} (h : ‖w - 1‖ < 1) : ‖w‖ = 1 := by simpa using neq (b := (1 : T)) (a := w) (by simpa)

theorem nzpow {w : T} (h : ‖w‖ = 1) (m : ℤ) : ‖w ^ m - 1‖ ≤ ‖w - 1‖ := by
  have k (n : ℕ) : ‖w ^ n - 1‖ ≤ ‖w - 1‖ := by simpa using norm_pow_sub_pow_le₂ h.le norm_one.le n
  have w0 : w ≠ 0 := by rintro rfl; simp at h
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using k n
  · rw [zpow_neg, zpow_natCast, show (w ^ n)⁻¹ - 1 = -(w ^ n)⁻¹ * (w ^ n - 1) by field_simp; ring]
    exact nmul (by simp [h]) (k n)

namespace Teich
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] (τ : Teich p T R) {x y : T}

theorem le (h : ‖x‖ ≤ ‖y‖) : ‖τ.tm x‖ ≤ ‖τ.tm y‖ := by
  rw [τ.normTeichmuller₂, τ.normTeichmuller₂]; exact Real.rpow_le_rpow (norm_nonneg _) h τ.e_pos.le
theorem le_one (h : ‖x‖ ≤ 1) : ‖τ.tm x‖ ≤ 1 := by simpa using τ.le (x := x) (y := 1) (by simpa)
theorem pos (h : x ≠ 0) : 0 < ‖τ.tm x‖ := by rw [τ.normTeichmuller₂]; positivity
theorem norm_inv (x : T) : ‖τ.tm x⁻¹‖ = ‖τ.tm x‖⁻¹ := by
  rw [τ.normTeichmuller₂, τ.normTeichmuller₂, _root_.norm_inv, Real.inv_rpow (norm_nonneg _)]
theorem norm_mul (x : T) (r : R) : ‖τ.tm x * r‖ = ‖τ.tm x‖ * ‖r‖ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  refine (norm_mul_le _ _).antisymm ?_
  have := norm_mul_le (τ.tm x⁻¹) (τ.tm x * r)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul, τ.norm_inv, le_inv_mul_iff₀ (τ.pos h)] at this
theorem add' (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖τ.tm (x + y) - (τ.tm x + τ.tm y)‖ ≤ τ.ε := by
  rw [← sub_sub]
  exact (τ.add x y).trans (mul_le_of_le_one_right τ.ε_pos.le (max_le (τ.le_one hx) (τ.le_one hy)))
theorem sub' (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖τ.tm x - τ.tm y - τ.tm (x - y)‖ ≤ τ.ε := by
  simpa [sub_sub] using τ.add' hy (norm_sub_le_of_le_ultrametric₂ hx hy)
theorem sub_le {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h1 : τ.ε ≤ r) (h2 : ‖τ.tm (x - y)‖ ≤ r) :
    ‖τ.tm x - τ.tm y‖ ≤ r := nle ((τ.sub' hx hy).trans h1) h2
theorem sum' {ι : Type} (s : Finset ι) {x : ι → T} (h : ∀ i, ‖x i‖ ≤ 1) :
    ‖τ.tm (∑ i ∈ s, x i) - ∑ i ∈ s, τ.tm (x i)‖ ≤ τ.ε := by
  induction s using Finset.cons_induction with
  | empty => simpa using τ.ε_pos.le
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact norm_sub_le_trans_ultrametric₂ (τ.add' (h a) (norm_sum_le_of_le_ultrametric zero_le_one fun i _ => h i)) (by simpa)

theorem pow_sub {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ τ.ε) (n : ℕ) :
    ‖a ^ p ^ n - b ^ p ^ n‖ ≤ τ.ε ^ n := by
  induction n with
  | zero => simpa using norm_sub_le_of_le_ultrametric₂ ha hb
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_succ']
    refine (norm_pow_p_sub hp.1 (npow ha _) (npow hb _) τ.norm_p ?_).trans (mul_le_mul_of_nonneg_left ih τ.ε_pos.le)
    exact (pow_le_of_le_one (norm_nonneg _) (norm_sub_le_of_le_ultrametric₂ (npow ha _) (npow hb _)) (by have := hp.1.two_le; omega)).trans
      ((norm_pow_sub_pow_le₂ ha hb _).trans h)

theorem cont : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x y : T), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ c ^ p ^ n →
    ‖τ.tm x - τ.tm y‖ ≤ τ.ε ^ n := by
  have := τ.ε_pos
  refine ⟨τ.ε ^ τ.e⁻¹, by positivity, fun n x y hx hy h => ?_⟩
  have hn := pow_ne_zero n hp.1.ne_zero
  obtain ⟨x, rfl⟩ := (frobeniusZPow p n).surjective x
  obtain ⟨y, rfl⟩ := (frobeniusZPow p n).surjective y
  rw [← map_sub] at h
  simp only [frobeniusIterate_natCast, norm_pow, map_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hn] at *
  refine τ.pow_sub (τ.le_one hx) (τ.le_one hy) (τ.sub_le hx hy le_rfl ?_) n
  rw [τ.normTeichmuller₂, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) this.le τ.e_pos]
  exact le_of_pow_le_pow_left₀ hn (by positivity) h

theorem norm_sub_one_mul (hx : ‖x‖ ≤ 1) (h : τ.ε < ‖τ.tm (x - 1)‖) (r : R) :
    ‖(τ.tm x - 1) * r‖ = ‖τ.tm (x - 1)‖ * ‖r‖ := by
  rcases eq_or_ne r 0 with rfl | h0
  · simp
  rw [← τ.norm_mul]
  refine neq ?_
  rw [← sub_mul, τ.norm_mul]
  refine (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ h) (by positivity))
  simpa using τ.sub' hx norm_one.le
end Teich

theorem norm_emb {κ : Type} [Field κ] [Fintype κ] (σ : κ →+* T) {a : κ} (h : a ≠ 0) : ‖σ a‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt (Fintype.one_lt_card (α := κ)))).1 (by
    rw [← norm_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one a h]; simp)
theorem norm_emb_le {κ : Type} [Field κ] [Fintype κ] (σ : κ →+* T) (a : κ) : ‖σ a‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (norm_emb σ h).le

theorem p_dvd_iff {κ : Type} [Field κ] [Fintype κ] [CharP κ p] (a : WittVector p κ) :
    (p : WittVector p κ) ∣ a ↔ WittVector.constantCoeff a = 0 :=
  Ideal.mem_span_singleton.symm.trans (WittVector.mem_span_p_iff_coeff_zero_eq_zero a)

namespace LT
variable {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] (L : LT p T f κ)

@[simp] theorem norm_c (x : L.X) : ‖L.c x‖ = ‖x‖ := by simpa [L.c_zero] using L.norm_sub x 0
theorem norm_pt {t : T} (h : ‖t‖ < 1) : ‖L.pt t‖ = ‖t‖ := by rw [← norm_c, L.c_pt t h]
theorem c_inj : Function.Injective L.c := fun x y h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← L.norm_sub, h]; simp
theorem ξ_pos : 0 < ‖L.ξ‖ := norm_pos_iff.2 L.ξ_ne
theorem c_ppow (k : ℕ) (x : L.X) : L.c ((p : WittVector p κ) ^ k • x) = L.c x ^ p ^ (f * k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, L.c_p, ih, ← pow_mul, ← pow_add]; rfl
theorem norm_ppow (k : ℕ) (x : L.X) : ‖(p : WittVector p κ) ^ k • x‖ = ‖x‖ ^ p ^ (f * k) := by
  rw [← norm_c, c_ppow, norm_pow, norm_c]
theorem norm_dvd {k : ℕ} {a : WittVector p κ} (h : (p : WittVector p κ) ^ k ∣ a) (x : L.X) :
    ‖a • x‖ ≤ ‖x‖ ^ p ^ (f * k) := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_comm, mul_smul, ← norm_ppow]; exact L.norm_smul _ _
theorem div (k : ℕ) (x : L.X) : ∃ y, x = (p : WittVector p κ) ^ k • y := by
  refine ⟨L.pt (frobeniusZPow p (-((f * k : ℕ) : ℤ)) (L.c x)), L.c_inj ?_⟩
  rw [c_ppow, L.c_pt, frobenius_pow_prime_pow, add_neg_cancel, frobeniusIterate_zero]
  rw [norm_frobeniusIterate, norm_c]
  exact Real.rpow_lt_one (norm_nonneg _) (L.norm_lt x) (zpow_pos pR0 _)
theorem c_smul (a : WittVector p κ) (x : L.X) :
    ‖L.c (a • x) - L.emb (WittVector.constantCoeff a) * L.c x‖ ≤ ‖x‖ ^ p ^ f := by
  rw [← L.c_teich, L.norm_sub, ← sub_smul]
  refine (L.norm_dvd (k := 1) ?_ x).trans (by simp)
  rw [pow_one, p_dvd_iff, map_sub]; simp
theorem E_le (x : L.X) : ‖L.E x - 1‖ ≤ max (‖L.ξ‖ ^ (4 / 5 : ℝ)) ‖x‖ := by
  obtain ⟨c, -, h1, h⟩ := L.E_diff
  exact nle ((h x).trans (max_le_max le_rfl (pow_le_of_le_one (norm_nonneg _) (L.norm_lt x).le two_ne_zero)))
    (nmul h1 (by simp))
@[simp] theorem norm_E (x : L.X) : ‖L.E x‖ = 1 :=
  none ((L.E_le x).trans_lt (max_lt (Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (by norm_num)) (L.norm_lt x)))
theorem E_ppow (k : ℕ) (x : L.X) : L.E ((p : WittVector p κ) ^ k • x) = frobeniusZPow p k (L.E x) := by
  rw [frobeniusIterate_natCast, ← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (WittVector p κ), Nat.cast_pow]

end LT
end
end ArtinSoluble.P.Phase
