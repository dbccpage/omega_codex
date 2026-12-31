import Gln.GaussianModel.AllRanks.Chain.Field.Period

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology NumberField IsDedekindDomain 𝔸 Set Real
open Matrix hiding vec

namespace Period

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

theorem mk_le_one {a : F} : FinitePlace.mk v a ≤ 1 ↔ v.valuation F a ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)]

theorem mk_lt_one {a : F} : FinitePlace.mk v a < 1 ↔ v.valuation F a < 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_lt_one, WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)]

theorem exists_denominator {a : F} (h : v.valuation F a ≤ 1) : ∃ d : Fˣ, IsIntegral ℤ d.1 ∧ v.valuation F d.1 = 1 ∧ IsIntegral ℤ (a * d) := by
  obtain ⟨r, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer a h
  have k := (v.valuation_eq_one_iff_notMem (K := F)).2 d.2
  exact ⟨.mk0 (algebraMap _ F d.1) fun z => by simp [z] at k, RingOfIntegers.isIntegral_coe _, k, by rw [Units.val_mk0, e]; exact RingOfIntegers.isIntegral_coe _⟩

theorem exists_centre (O : ValuationSubring F) (i : ∀ a : 𝓞 F, ↑a ∈ O) {p : ℕ} (pp : p.Prime) (k : ∀ d : ℕ, ¬p ∣ d → (d : F)⁻¹ ∈ O) :
    ∃ v : HeightOneSpectrum (𝓞 F), ↑p ∈ v.asIdeal ∧ ∀ a ∉ v.asIdeal, (a : F)⁻¹ ∈ O := by
  let P : Ideal (𝓞 F) := (IsLocalRing.maximalIdeal O).comap ((algebraMap (𝓞 F) F).codRestrict O i)
  have e (a : 𝓞 F) : a ∈ P ↔ (a : F) = 0 ∨ (a : F)⁻¹ ∉ O := (O.coe_mem_nonunits_iff (a := ⟨a, i a⟩)).symm.trans O.mem_nonunits_iff_or
  suffices ∃ v : HeightOneSpectrum (𝓞 F), ↑p ∈ v.asIdeal ∧ P ≤ v.asIdeal from
    this.imp fun v h => ⟨h.1, fun a m => by_contra fun o => m (h.2 ((e a).2 (.inr o)))⟩
  obtain z | z := eq_or_ne P ⊥
  · have := Fact.mk pp
    obtain ⟨Q, m, l⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
    have o : ↑p ∈ Q := by simpa using l.over.le (Ideal.mem_span_singleton_self _)
    exact ⟨⟨Q, m.isPrime, fun z => pp.ne_zero (by simpa [z] using o)⟩, o, z ▸ bot_le⟩
  have Q : P.IsPrime := inferInstance
  obtain ⟨j, d, o, f⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mt Ideal.absNorm_eq_zero_iff.1 z) p pp.ne_one
  have m := P.absNorm_mem
  rw [f] at m; push_cast at m
  refine ⟨⟨P, Q, z⟩, Q.mem_of_pow_mem j ((Q.mem_or_mem m).resolve_right fun m => ?_), le_rfl⟩
  obtain rfl : d = 0 := by simpa [k d o] using (e _).1 m
  exact o (dvd_zero p)

end Period

variable {n : ℕ} [HasField n] (c : Chain n) {t : ℝ} {x : Fin n → 𝔸} (M : ℕ) [NeZero M]

theorem exists_prime : ∃ v : HeightOneSpectrum (𝓞 (Fld n)), (c.leg : 𝓞 (Fld n)) ∈ v.asIdeal ∧
    (c.IsFixed → c.z = 0 → ∀ a : (Fld n)ˣ, v.valuation _ a.1 ≤ 1 → ∀ t ∈ c.times 1, c.shift 1 a t ≤ t) := by
  by_cases h : c.IsFixed ∧ c.z = 0; swap
  · exact (Period.exists_centre (F := Fld n) ⊤ (fun _ => trivial) c.leg_prime fun _ _ => trivial).imp fun _ k => ⟨k.1, fun a b => (h ⟨a, b⟩).elim⟩
  obtain ⟨h, s⟩ := h
  obtain ⟨r, R⟩ := c.nonempty_times 1
  obtain ⟨v, m, k⟩ := Period.exists_centre (Period.ring 1 h R) (fun a => Period.int_mem_ring 1 h R (RingOfIntegers.isIntegral_coe a)) c.leg_prime fun d o x m => by
    rw [show (d : Fld n)⁻¹ = (d : ℚ)⁻¹ • 1 by simp [Rat.smul_def], map_smul, map_one, smul_mulVec, one_mulVec]; exact c.inv_smul_mem_group 1 s o m
  refine ⟨v, m, fun _ _ a l t T => ?_⟩
  obtain ⟨d, i, e, j⟩ := Period.exists_denominator l
  have f := Period.shift_eq_of_inv_mem 1 h s R i (d.val_inv_eq_inv_val ▸ k ⟨d.1, i⟩ ((v.valuation_eq_one_iff_notMem (K := Fld n)).1 e))
  simpa only [h.shift_mul 1 a d T, Period.shift_eq_self 1 h s R i f T] using Period.shift_le (a := a * d) 1 h s T j

def prime : HeightOneSpectrum (𝓞 (Fld n)) := c.exists_prime.choose

theorem leg_mem_prime : (c.leg : 𝓞 (Fld n)) ∈ c.prime.asIdeal := c.exists_prime.choose_spec.1

theorem log_leg_neg : log (FinitePlace.mk c.prime (c.leg : Fld n)) < 0 :=
  log_neg (FinitePlace.pos_iff.2 (mod_cast c.leg_prime.ne_zero)) <| Period.mk_lt_one.2 <| by
    simpa using (c.prime.valuation_lt_one_iff_mem (K := Fld n) _).2 c.leg_mem_prime

open Classical in
def zFin (v : HeightOneSpectrum (𝓞 (Fld n))) : ℝ := if v = c.prime then c.zp c.leg / -log (FinitePlace.mk v (c.leg : Fld n)) else 0

theorem zFin_prime : c.zFin c.prime = c.zp c.leg / -log (FinitePlace.mk c.prime (c.leg : Fld n)) := ite_eq_left rfl

theorem zFin_of_ne {v} (h : v ≠ c.prime) : c.zFin v = 0 := ite_eq_right h

theorem zFin_nonneg (v) : 0 ≤ c.zFin v := by
  obtain rfl | h := eq_or_ne v c.prime
  exacts [c.zFin_prime ▸ div_nonneg (c.fibreWeight_nonneg _) (neg_nonneg.2 c.log_leg_neg.le), (c.zFin_of_ne h).ge]

theorem zFin_of_z_pos (h : 0 < c.z) (v) : c.zFin v = 0 := by simp [zFin, c.zp_eq_zero_of_z_pos h]

namespace IsFixed

variable {c} (h : c.IsFixed)
include h

theorem shift_le (s : c.z = 0) {a : (Fld n)ˣ} (v : c.prime.valuation _ a.1 ≤ 1) (ht : t ∈ c.times M) : c.shift M a t ≤ t :=
  ((c.strictMonoOn_timeChange M 1).le_iff_le (h.shift_mem M a ht) ht).1 (h.shift_timeChange M 1 a ht ▸ c.exists_prime.choose_spec.2 h s a v _ (c.timeChange_mem_times M 1 ht))

theorem shift_eq_self (s : c.z = 0) {a : (Fld n)ˣ} (v : c.prime.valuation _ a.1 = 1) (ht : t ∈ c.times M) : c.shift M a t = t :=
  (h.shift_le M s v.le ht).antisymm ((h.shift_inv M a ht).ge.trans (h.shift_le M s (by simp [v]) (h.shift_mem M a ht)))

theorem mult_mem_group (s : c.z = 0) {a : Fld n} (v : c.prime.valuation _ a ≤ 1) (m : x ∈ c.group M t) : multIn n 𝔸 a *ᵥ x ∈ c.group M t := by
  by_cases ht : t ∈ c.times M; swap
  · rw [c.group_of_notMem M ht] at m ⊢; exact h.mult_mem_core a m
  obtain rfl | z := eq_or_ne a 0
  · simp
  exact (Period.mem_ring_iff (a := .mk0 a z) M h ht).2 (c.group_mono M (h.shift_le M s v ht)) x m

theorem int_mem_group (s : c.z = 0) (a : 𝓞 (Fld n)) (m : x ∈ c.group M t) : multIn n 𝔸 a *ᵥ x ∈ c.group M t :=
  h.mult_mem_group M s (c.prime.valuation_le_one a) m

theorem tendsto_of_mem_group (s : c.z = 0) (ht : t ∈ c.times M) (m : x ∈ c.group M t) (r : real x = 0) {a : Fld n} (v : c.prime.valuation _ a < 1) :
    Tendsto (fun k : ℕ => multIn n 𝔸f (a ^ k) *ᵥ finite x) atTop (𝓝 0) := fun U o => by
  obtain ⟨L, z, sub⟩ := (divisible_ne_zero.and (eventually_lattice_subset o)).exists
  obtain ⟨D, z', l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  have : NeZero L := ⟨z⟩
  obtain ⟨q, z, B⟩ : ∃ q : Fld n, q ≠ 0 ∧ multIn n 𝔸 q *ᵥ x ∈ Period.seed n L := by
    refine ⟨(latticeDenominator n * L * D : ℚ) • 1, by simp [z, z', latticeDenominator_ne_zero], Period.box_subset L ?_⟩
    rw [map_smul, map_one, smul_mulVec, one_mulVec, mem_box_zero, map_smul, map_smul, r]
    exact ⟨smul_zero _, by simpa only [mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 z' : (D : ℚ) ≠ 0)] using smul_mem_lattice (latticeDenominator n * L * D) l⟩
  have p : 0 < FinitePlace.mk c.prime q := FinitePlace.pos_iff.2 z
  refine mem_map.2 (((tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg _ a) (Period.mk_lt_one.2 v)).eventually_le_const p).mono fun k l => sub _ ?_)
  obtain ⟨d, i, e, j⟩ := Period.exists_denominator (v := c.prime) (a := a ^ k / q) (Period.mk_le_one.1 (by rwa [map_div₀, map_pow, div_le_one p]))
  have T := c.timeChange_mem_times M L ht
  have B := Period.mult_mem_seed L j B
  rw [← Period.mul_mulVec, mul_right_comm, div_mul_cancel₀ _ z, mul_comm, Period.mul_mulVec] at B
  have := (Period.seed_subset L (Period.mem_seed_of_mult L h s T i (h.shift_eq_self L s e T)
    ((c.group_timeChange M L ht).ge (h.mult_mem_group M s (by rw [map_pow]; exact pow_le_one' v.le k) m)) B)).2
  rwa [finite_mulVec, show Matrix.map _ Prod.snd = _ from map_multIn n (RingHom.snd ℝ 𝔸f) _] at this

theorem fieldAnomaly_nonneg (s : c.z = 0) {a : (Fld n)ˣ} (v : c.prime.valuation _ a.1 ≤ 1) : 0 ≤ c.fieldAnomaly a := by
  obtain ⟨β, B⟩ := exists_bump_at (u := (0 : Fin n → 𝔸)) univ_mem
  refine le_of_tendsto ((c.tendsto_upto_atBot (φ := (multGL n a)⁻¹ • β - β) (by simp)).comp (c.tendsto_radius 1)) ((c.eventually_mem_times 1).mono fun t T => ?_)
  have := (integral_nonneg B.1).trans_eq (c.integral_between 1 (h.shift_le 1 s v T) T β)
  rw [Function.comp_apply, map_sub, ← c.before_eq_upto 1 T, ← c.before_eq_upto 1 T, h.before_shift 1 a T, B.3 rfl]; linarith

theorem fieldAnomaly_of_sharp (s : c.z = 0) (a : (Fld n)ˣ) : c.fieldAnomaly a = -(c.zFin c.prime * log (FinitePlace.mk c.prime a.1)) := by
  obtain ⟨p, e⟩ : IsUnit (c.leg : Fld n) := Ne.isUnit (mod_cast c.leg_prime.ne_zero)
  have P : c.fieldAnomaly p = c.zp c.leg := by rw [c.fieldAnomaly_rat (k := c.leg) (by simpa), c.anomaly_nat c.leg_prime.ne_zero, s]; ring
  have L := c.log_leg_neg
  have pos (b : (Fld n)ˣ) : 0 < FinitePlace.mk c.prime b.1 := FinitePlace.pos_iff.2 b.ne_zero
  obtain ⟨y, f⟩ : ∃ y, log (FinitePlace.mk c.prime a.1) = y * -log (FinitePlace.mk c.prime (c.leg : Fld n)) := ⟨_, (div_mul_cancel₀ _ (neg_pos.2 L).ne').symm⟩
  have key (k : ℤ) : -c.zp c.leg ≤ k * (c.fieldAnomaly a + y * c.zp c.leg) := by
    have := h.fieldAnomaly_nonneg s (a := a ^ k * p ^ ⌈k * y⌉) <| Period.mk_le_one.1 <| (log_nonpos_iff (pos _).le).1 <| by
      rw [Units.val_mul, map_mul, log_mul (pos _).ne' (pos _).ne']
      simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, log_zpow, f, e]; nlinarith [Int.le_ceil (k * y)]
    rw [h.fieldAnomaly_mul, h.fieldAnomaly_zpow, h.fieldAnomaly_zpow, P] at this
    nlinarith [Int.ceil_lt_add_one (k * y), c.fibreWeight_nonneg c.leg]
  have : c.fieldAnomaly a + y * c.zp c.leg = 0 := by_contra fun z => by
    obtain ⟨k, l⟩ := exists_lt_nsmul (abs_pos.2 z) (c.zp c.leg)
    have u := key k; have v := key (-k)
    push_cast at u v
    obtain e | e := abs_choice (c.fieldAnomaly a + y * c.zp c.leg) <;> rw [e, nsmul_eq_mul] at l <;> linarith
  rw [zFin_prime, f, mul_left_comm, div_mul_cancel₀ _ (neg_pos.2 L).ne']; linarith

end IsFixed

end Grand.Chain
