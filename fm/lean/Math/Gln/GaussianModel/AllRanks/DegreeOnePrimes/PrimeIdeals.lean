import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Defs

noncomputable section

namespace Grand.FPrime
open NumberField Filter Finset Module Function IsDedekindDomain
open GaussianFoundations.Ideles (Place pnorm)
variable {F : Type} [Field F] [NumberField F] (𝔭 : FPrime F) {a : 𝓞 F} {k : ℕ}

def intHom : 𝓞 F →+* ℤ_[𝔭.p] := 𝔭.toInt.comp ((algebraMap (𝓞 F) F).codRestrict _ 𝔭.coe_mem)

def resPow (k : ℕ) : 𝓞 F →+* ZMod (𝔭.p ^ k) := (PadicInt.toZModPow k).comp 𝔭.intHom

omit [NumberField F] in
theorem resPow_eq_zero : 𝔭.resPow k a = 0 ↔ ‖𝔭.hom a‖ ≤ ((𝔭.p : ℕ) ^ k : ℝ)⁻¹ := by
  rw [← zpow_natCast, ← zpow_neg]
  exact (SetLike.ext_iff.1 (PadicInt.ker_toZModPow k) _).trans (PadicInt.norm_le_pow_iff_mem_span_pow (𝔭.intHom a) k).symm

theorem absNorm_ker {n} (f : 𝓞 F →+* ZMod n) : (RingHom.ker f).absNorm = n :=
  (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans (Nat.card_zmod n)

theorem mem_place_pow : a ∈ 𝔭.place.asIdeal ^ k ↔ 𝔭.resPow k a = 0 := by
  obtain ⟨I, e⟩ : RingHom.ker (𝔭.resPow k) ∣ 𝔭.place.asIdeal ^ k := by
    change _ ∣ RingHom.ker (PadicInt.toZMod.comp 𝔭.intHom) ^ k
    simp only [Ideal.dvd_iff_le, resPow, ← RingHom.comap_ker, PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow ..
  have := congrArg Ideal.absNorm e
  rw [map_pow, show 𝔭.place.asIdeal.absNorm = _ from 𝔭.pnorm_place] at this
  rw [e, show I = ⊤ by simpa [absNorm_ker, 𝔭.p.2.ne_zero] using this]; simp

theorem place_injective : Injective (place (F := F)) := fun 𝔭 𝔮 e => by
  have h k : RingHom.ker (𝔭.resPow k) = RingHom.ker (𝔮.resPow k) := by ext; simp [← mem_place_pow, e]
  have v : 𝔭.p = 𝔮.p := Subtype.ext (𝔭.pnorm_place.symm.trans (e ▸ 𝔮.pnorm_place))
  cases 𝔭; cases 𝔮; cases v; congr
  exact IsFractionRing.ringHom_ext (A := 𝓞 F) fun a => congrArg Subtype.val <| RingHom.congr_fun
    (PadicInt.toZModPow_eq_iff_ext.1 fun k => ZMod.ringHom_eq_of_ker_eq _ _ (h k)) a

theorem exists_order (z : a ≠ 0) : ∃ m : ℕ, ‖𝔭.hom a‖ = ((𝔭.p : ℕ) ^ m : ℝ)⁻¹ ∧ ∀ k, a ∈ 𝔭.place.asIdeal ^ k ↔ k ≤ m := by
  have e : ‖𝔭.hom a‖ = ((𝔭.p : ℕ) ^ (𝔭.intHom a).valuation : ℝ)⁻¹ :=
    (PadicInt.norm_eq_zpow_neg_valuation (x := 𝔭.intHom a) (PadicInt.coe_ne_zero.1 (show 𝔭.hom a ≠ 0 by simpa))).trans (by simp)
  have o : (1 : ℝ) < (𝔭.p : ℕ) := mod_cast 𝔭.p.2.one_lt
  exact ⟨_, e, fun k => by rw [mem_place_pow, resPow_eq_zero, e, inv_le_inv₀ (by positivity) (by positivity), pow_le_pow_iff_right₀ o]⟩

theorem adicAbv_place (c : F) : NumberField.HeightOneSpectrum.adicAbv F 𝔭.place c = ‖𝔭.hom c‖ := by
  suffices h : ∀ a : 𝓞 F, NumberField.HeightOneSpectrum.adicAbv F 𝔭.place (algebraMap _ _ a) = ‖𝔭.hom (algebraMap _ _ a)‖ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    simp only [map_div₀, norm_div, h]
  intro a
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨m, e, h⟩ := 𝔭.exists_order z
  obtain ⟨l, v⟩ : ∃ l : ℕ, 𝔭.place.intValuation a = WithZero.exp (-(l : ℤ)) := ⟨_, 𝔭.place.intValuation_if_neg z⟩
  obtain rfl : l = m := eq_of_forall_le_iff fun k => by rw [← h, ← 𝔭.place.intValuation_le_pow_iff_mem, v]; simp
  rw [NumberField.HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.valuation_of_algebraMap, v, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  refine .trans ?_ e.symm
  change (((pnorm 𝔭.place : NNReal) ^ (-(l : ℤ)) : NNReal) : ℝ) = _
  rw [pnorm_place]; simp

theorem exists_place {v : Place F} (P : (pnorm v).Prime) (u : (pnorm v : 𝓞 F) ∉ v.asIdeal ^ 2) : ∃ 𝔭 : FPrime F, 𝔭.place = v := by
  obtain ⟨w, e⟩ := Ideal.dvd_span_singleton.2 v.asIdeal.absNorm_mem
  unfold pnorm at P u
  generalize n : v.asIdeal.absNorm = q at *
  have := Fact.mk P
  have key k : ∃ f : 𝓞 F →+* ZMod (q ^ k), ∀ a, f a = 0 ↔ a ∈ v.asIdeal ^ k := by
    have c : Nat.card (𝓞 F ⧸ v.asIdeal ^ k) = q ^ k := n ▸ map_pow Ideal.absNorm ..
    have := Nat.finite_of_card_ne_zero (c.trans_ne (NeZero.ne _))
    have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal ^ k)
    have z (j : ℕ) : q ^ j • (1 : 𝓞 F ⧸ v.asIdeal ^ k) = 0 ↔ v.asIdeal ^ k ∣ v.asIdeal ^ j * w ^ j := by
      rw [← mul_pow, ← e, Ideal.span_singleton_pow, Ideal.dvd_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; simp
    have : CharP (𝓞 F ⧸ v.asIdeal ^ k) (q ^ k) := (CharP.addOrderOf_one _).congr _ <| by
      cases k with
      | zero => exact Nat.dvd_one.1 (addOrderOf_dvd_of_nsmul_eq_zero ((z 0).2 (dvd_mul_right ..)))
      | succ k =>
        refine addOrderOf_eq_prime_pow (fun h => u ?_) ((z _).2 (dvd_mul_right ..))
        rw [z, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)] at h
        rw [← Ideal.dvd_span_singleton, e, sq]; exact mul_dvd_mul_left _ (v.prime.dvd_of_dvd_pow h)
    exact ⟨(ZMod.ringEquiv _ (Fintype.card_eq_nat_card.trans c)).symm.toRingHom.comp (Ideal.Quotient.mk _), by simp [Ideal.Quotient.eq_zero_iff_mem]⟩
  choose f h using key
  have c k l (le : k ≤ l) : (ZMod.castHom (pow_dvd_pow q le) _).comp (f l) = f k := RingHom.ext fun a => by
    have := (h k _).2 (Ideal.pow_le_pow_right le ((h l ((f l a).val - a)).1 (by rw [map_sub, map_natCast]; simp)))
    rw [map_sub, map_natCast] at this; simpa [sub_eq_zero] using this
  have i : Injective (PadicInt.lift c) := (injective_iff_map_eq_zero _).2 fun a z => by
    have := map_dvd (PadicInt.lift c) (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (.span {a})))
    rwa [z, zero_dvd_iff, map_natCast, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at this
  let 𝔭 : FPrime F := ⟨⟨q, P⟩, IsFractionRing.lift (g := PadicInt.Coe.ringHom.comp (PadicInt.lift c)) (Subtype.val_injective.comp i)⟩
  have t : 𝔭.intHom = PadicInt.lift c := RingHom.ext fun a => Subtype.ext
    (IsFractionRing.lift_algebraMap (K := F) (g := PadicInt.Coe.ringHom.comp (PadicInt.lift c)) (Subtype.val_injective.comp i) a)
  refine ⟨𝔭, HeightOneSpectrum.ext (v.isMaximal.eq_of_le 𝔭.place.isPrime.ne_top fun a m => ?_).symm⟩
  rw [← pow_one 𝔭.place.asIdeal, mem_place_pow, resPow, t]
  exact (RingHom.congr_fun (PadicInt.lift_spec c 1) a).trans ((h 1 a).2 (by simpa))

variable (F) in
theorem eventually_place : ∀ᶠ v : Place F in cofinite, (pnorm v).Prime → ∃ 𝔭 : FPrime F, 𝔭.place = v :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ))).eventually_cofinite_notMem.mono fun w n P => exists_place P fun m => n <| by
    have := Fact.mk P
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := .span {(pnorm w : ℤ)}) w.asIdeal 2 (by simp [P.ne_zero]) (by simpa [Ideal.map_span, Ideal.dvd_span_singleton] using m)

theorem one_le_norm_mul {c : 𝓞 F} (z : c ≠ 0) (S : Finset (FPrime F)) : 1 ≤ |(Algebra.norm ℤ c : ℝ)| * ∏ 𝔭 ∈ S, ‖𝔭.hom c‖ := by
  choose m e h using fun 𝔭 : FPrime F => 𝔭.exists_order z
  have : ∏ 𝔭 ∈ S, 𝔭.place.asIdeal ^ m 𝔭 ∣ Ideal.span {c} := prod_dvd_of_coprime
    (fun _ _ _ _ n => (HeightOneSpectrum.isCoprime_of_ne _ _ (place_injective.ne n)).pow) fun 𝔭 _ => Ideal.dvd_span_singleton.2 ((h ..).2 le_rfl)
  replace := Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa)) (map_dvd Ideal.absNorm this)
  simp only [map_prod, map_pow, show ∀ 𝔭 : FPrime F, 𝔭.place.asIdeal.absNorm = _ from pnorm_place, Ideal.absNorm_span_singleton] at this
  simp only [e, prod_inv_distrib]
  rw [le_mul_inv_iff₀ (prod_pos fun 𝔭 _ => pow_pos (mod_cast 𝔭.p.2.pos) _), one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this

theorem norm_le_of_res (h : 𝔭.res a = 0) : ‖𝔭.hom a‖ ≤ ((𝔭.p : ℕ) : ℝ)⁻¹ := by
  simpa using (𝔭.resPow_eq_zero (k := 1) (a := a)).1 (𝔭.mem_place_pow.1 (by rwa [pow_one]))

theorem sum_log_le {c : 𝓞 F} (z : c ≠ 0) {S : Finset (FPrime F)} (h : ∀ 𝔭 ∈ S, 𝔭.res c = 0) : ∑ 𝔭 ∈ S, Real.log (𝔭.p : ℕ) ≤ Real.log |(Algebra.norm ℤ c : ℝ)| := by
  have pos : (0 : ℝ) < ∏ 𝔭 ∈ S, ((𝔭.p : ℕ) : ℝ) := prod_pos fun 𝔭 _ => mod_cast 𝔭.p.2.pos
  rw [← Real.log_prod (prod_ne_zero_iff.1 pos.ne')]
  refine Real.log_le_log pos ((one_le_div pos).1 ((one_le_norm_mul z S).trans ?_))
  rw [div_eq_mul_inv, ← prod_inv_distrib]; gcongr with 𝔭 m; exact 𝔭.norm_le_of_res (h 𝔭 m)

end FPrime

namespace SplitsIn
open NumberField IsUltrametricDist
variable {F : Type} [Field F] [NumberField F] {q : Nat.Primes}

omit [NumberField F] in
theorem norm_le_one (g : F →+* PadicAlgCl q) (a : 𝓞 F) : ‖g a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl q))).isIntegral_iff_v_le_one.1 (a.2.map g.toIntAlgHom).tower_top

theorem of_hom {M : Type} [Field M] [NumberField M] (f : F →+* M) (h : SplitsIn M q) : SplitsIn F q := fun c => by
  obtain ⟨b, e⟩ := h (RingOfIntegers.mapRingHom f c)
  have z := q.2.ne_zero
  have : f ((c ^ (q : ℕ) - c) / (q : ℕ)) = b := by
    rw [map_div₀, div_eq_iff (by simpa), mul_comm]; simpa using congrArg (algebraMap _ M) e
  exact ⟨⟨_, (isIntegral_algHom_iff f.toIntAlgHom f.injective).1 ((congrArg (IsIntegral ℤ) this).mpr b.isIntegral_coe)⟩,
    RingOfIntegers.ext (mul_div_cancel₀ ((c : F) ^ (q : ℕ) - c) (Nat.cast_ne_zero.2 z)).symm⟩

variable (h : SplitsIn F q) (g : F →+* PadicAlgCl q)
include h

theorem exists_near (k : ℕ) (a : 𝓞 F) : ∃ m : ℤ, ‖g a - m‖ ≤ ((q : ℕ) : ℝ)⁻¹ ^ (k + 1) := by
  have nq : ‖((q : ℕ) : PadicAlgCl q)‖ = ((q : ℕ) : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[q] _), norm_algebraMap', Padic.norm_p]
  have lt : ((q : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast q.2.one_lt)
  have eq (a : 𝓞 F) (m : ℤ) : ∃ b : 𝓞 F, g a - m = (g a - m) ^ (q : ℕ) + (q : ℕ) * g b := (h (a - m)).elim fun b e => ⟨-b, by
    have : (g a - m) ^ (q : ℕ) - (g a - m) = (q : ℕ) * g b := by simpa using congrArg (g.comp (algebraMap _ F)) e
    rw [show g (-b : 𝓞 F) = -g b by simp]; linear_combination -this⟩
  induction k generalizing a with
  | zero =>
    let I : Ideal (𝓞 F) :=
      { carrier := {a | ‖g a‖ < 1}
        zero_mem' := by simp
        add_mem' := fun {a b} h k => by simpa using (norm_add_le_max (g a) (g b)).trans_lt (max_lt h k)
        smul_mem' := fun a b h => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one g a)).trans_lt h }
    have mem a : a ∈ I ↔ ‖g a‖ < 1 := .rfl
    have prime : I.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem], fun {a b} h => by
      contrapose! h; simp only [mem, not_lt] at h ⊢; simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
    have o : ((q : ℕ) : 𝓞 F) ∈ I := (mem _).2 (by simpa using nq.trans_lt lt)
    have := prime.isMaximal fun e => q.2.ne_zero (by simpa [e] using o)
    let _ := Ideal.Quotient.field I
    have : CharP (𝓞 F ⧸ I) q := (CharP.charP_iff_prime_eq_zero q.2).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 o)
    obtain ⟨m, e⟩ := (mem_bot_iff_intCast q (𝓞 F ⧸ I)).1 ((Subfield.mem_bot_iff_pow_eq_self (𝓞 F ⧸ I) q (x := Ideal.Quotient.mk I a)).2
      (by rw [← map_pow, Ideal.Quotient.eq]; exact I.mem_of_dvd (h a) o))
    have l : ‖g a - m‖ < 1 := by simpa using (mem (a - m)).1 (Ideal.Quotient.eq.1 (by rw [← e, map_intCast]))
    obtain ⟨b, e⟩ := eq a m
    refine ⟨m, not_lt.1 fun n => ((congrArg norm e).trans_le (norm_add_le_max ..)).not_gt (max_lt ?_ (n.trans_le' ?_))⟩
    · rw [norm_pow]; exact pow_lt_self_of_lt_one₀ (n.trans_le' (by positivity)) l q.2.one_lt
    · grw [norm_mul, nq, norm_le_one]; simp
  | succ k ih =>
    obtain ⟨m, l⟩ := ih a
    obtain ⟨b, e⟩ := eq a m
    obtain ⟨m', l'⟩ := ih b
    refine ⟨m + (q : ℕ) * m', ?_⟩
    rw [show g a - (m + (q : ℕ) * m' : ℤ) = (g a - m) ^ (q : ℕ) + (q : ℕ) * (g b - m') by push_cast; linear_combination e]
    refine (norm_add_le_max ..).trans (max_le ?_ ?_)
    · grw [norm_pow, l, ← pow_mul]; exact pow_le_pow_of_le_one (by positivity) lt.le (by nlinarith [q.2.two_le])
    · grw [norm_mul, nq, l', ← pow_succ']

theorem exists_hom : ∃ f : F →+* ℚ_[q], ∀ c, g c = algebraMap _ _ (f c) := by
  let j := algebraMap ℚ_[q] (PadicAlgCl q)
  have int (a : 𝓞 F) : g a ∈ j.fieldRange := (algebraMap_isometry ℚ_[q] (PadicAlgCl q)).isClosedEmbedding.isClosed_range.closure_subset <|
    Metric.mem_closure_range_iff.2 fun ε z => by
      obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one z (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 q.2.one_lt))
      obtain ⟨m, e⟩ := h.exists_near g k a
      exact ⟨m, by
        rw [map_intCast, dist_eq_norm]; exact (e.trans (pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one _) k.le_succ)).trans_lt l⟩
  have all (c) : g c ∈ j.fieldRange := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    rw [map_div₀]; exact div_mem (int a) (int b)
  exact ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp (g.codRestrict _ all), fun c => (j.rangeRestrictFieldEquiv_apply_symm_apply ⟨_, all c⟩).symm⟩

theorem exists_res : ∃ res : 𝓞 F →+* ZMod q, ∀ c : 𝓞 F, ‖g c‖ ≤ 1 ∧ ‖((res c).val : PadicAlgCl q) - g c‖ < 1 := by
  obtain ⟨f, e⟩ := h.exists_hom g
  refine ⟨FPrime.res ⟨q, f⟩, fun c => ⟨norm_le_one g c, ?_⟩⟩
  rw [e, ← map_natCast (algebraMap ℚ_[q] _), ← map_sub, norm_algebraMap']
  have := (FPrime.res_eq_zero ⟨q, f⟩ (c := (FPrime.res ⟨q, f⟩ c).val - c)).1 (by rw [map_sub, map_natCast]; simp)
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_natCast] using this

end Grand.SplitsIn
