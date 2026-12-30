import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial PowerSeries

namespace ArtinAllFieldsProofs.ArcExistence

namespace NewtonPuiseuxRoot

def ex {R : Type} [CommRing R] (e : ℕ) (he : e ≠ 0) : R⟦X⟧ →+* R⟦X⟧ :=
  (PowerSeries.expand e he : R⟦X⟧ →ₐ[R] R⟦X⟧).toRingHom

theorem ex_apply {R : Type} [CommRing R] (e : ℕ) (he : e ≠ 0) (f : R⟦X⟧) :
    ex e he f = PowerSeries.expand e he f := rfl

theorem coeff_ex {R : Type} [CommRing R] (e : ℕ) (he : e ≠ 0) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (ex e he f) = if e ∣ n then PowerSeries.coeff (n / e) f else 0 := by
  rw [ex_apply, PowerSeries.coeff_expand]

theorem ex_ex {R : Type} [CommRing R] (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ex a ha).comp (ex b hb) = (ex (b * a) (mul_ne_zero hb ha) : R⟦X⟧ →+* R⟦X⟧) := by
  refine RingHom.ext fun f => PowerSeries.ext fun n => ?_
  rw [RingHom.comp_apply, coeff_ex, coeff_ex]
  by_cases h1 : a ∣ n
  · obtain ⟨m, rfl⟩ := h1
    rw [if_pos (dvd_mul_right a m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero ha), coeff_ex]
    by_cases h2 : b ∣ m
    · obtain ⟨j, rfl⟩ := h2
      rw [if_pos (dvd_mul_right b j), if_pos ⟨j, by ring⟩,
        Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb),
        show a * (b * j) = (b * a) * j by ring,
        Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero (mul_ne_zero hb ha))]
    · rw [if_neg h2, if_neg]
      rintro ⟨j, hj⟩
      apply h2
      refine ⟨j, ?_⟩
      have : a * m = a * (b * j) := by rw [hj]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) this
  · rw [if_neg h1, coeff_ex, if_neg]
    rintro ⟨j, hj⟩
    exact h1 ⟨b * j, by rw [hj]; ring⟩

theorem eval₂_taylor {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (t : R) (g : R[X]) (x : S) :
    (Polynomial.taylor t g).eval₂ ψ x = g.eval₂ ψ (x + ψ t) := by
  rw [← Polynomial.eval_map, Polynomial.map_taylor, Polynomial.taylor_eval, Polynomial.eval_map]

theorem tschirnhaus_taylor_coeff {R : Type} [CommRing R] (g : R[X]) (t : R) (m : ℕ) (hn : g.natDegree = m + 1)
    (hm : g.Monic) :
    (Polynomial.taylor t g).coeff m = g.coeff m + ((m + 1 : ℕ) : R) * t := by
  have hd : Polynomial.hasseDeriv m g =
      Polynomial.C (g.coeff m) + Polynomial.C ((m + 1 : ℕ) : R) * Polynomial.X := by
    ext j
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X]
    rcases j with _ | _ | j
    · simp
    · have h1 : g.coeff (1 + m) = 1 := by
        rw [add_comm, ← hn]; exact hm.coeff_natDegree
      rw [h1, add_comm 1 m, Nat.choose_succ_self_right]
      simp
    · have h0 : g.coeff (j + 1 + 1 + m) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      simp
  rw [Polynomial.taylor_coeff, hd]
  simp

theorem exists_mult {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (P : k[X]) (m : ℕ)
    (hP : P.Monic) (hd : P.natDegree = m + 1) (hc : P.coeff m = 0)
    (i0 : ℕ) (hi0 : i0 < m + 1) (hne : P.coeff i0 ≠ 0) :
    ∃ c : k, 0 < P.rootMultiplicity c ∧ P.rootMultiplicity c < m + 1 := by
  obtain ⟨c, hc'⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd]; exact_mod_cast Nat.succ_ne_zero m)
  refine ⟨c, (Polynomial.rootMultiplicity_pos hP.ne_zero).2 hc', ?_⟩
  by_contra hge
  push Not at hge
  have hdvd : (Polynomial.X - Polynomial.C c) ^ (m + 1) ∣ P :=
    (pow_dvd_pow _ hge).trans (Polynomial.pow_rootMultiplicity_dvd P c)
  have hmon : ((Polynomial.X - Polynomial.C c) ^ (m + 1)).Monic := (Polynomial.monic_X_sub_C c).pow _
  have heq : P = (Polynomial.X - Polynomial.C c) ^ (m + 1) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon hP hdvd (by
      rw [hd, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
  have hsub : (Polynomial.X - Polynomial.C c : k[X]) = Polynomial.X + Polynomial.C (-c) := by
    rw [map_neg, sub_eq_add_neg]
  have hcm : P.coeff m = (-c) * ((m + 1 : ℕ) : k) := by
    rw [heq, hsub, Polynomial.coeff_X_add_C_pow, Nat.choose_succ_self_right,
      show m + 1 - m = 1 by omega, pow_one]
  rw [hc] at hcm
  have hm0 : ((m + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 hcm.symm with h | h
    · exact neg_eq_zero.1 h
    · exact absurd h hm0
  apply hne
  rw [heq, hc0, map_zero, sub_zero, Polynomial.coeff_X_pow, if_neg (by omega)]


theorem weier_step {k : Type} [Field k] (h : k⟦X⟧[X]) (hm : h.Monic) (c : k) :
    ∃ f : k⟦X⟧[X], f.Monic ∧
      f.natDegree = (h.map PowerSeries.constantCoeff).rootMultiplicity c ∧
      f ∣ Polynomial.taylor (PowerSeries.C c) h := by
  set H := Polynomial.taylor (PowerSeries.C c) h with hHdef
  set mu := (h.map PowerSeries.constantCoeff).rootMultiplicity c with hmu
  have hHmon : H.Monic := by
    rw [hHdef, Polynomial.taylor_apply]; exact hm.comp_X_add_C _
  have hHbar : H.map PowerSeries.constantCoeff =
      Polynomial.taylor c (h.map PowerSeries.constantCoeff) := by
    rw [hHdef, Polynomial.map_taylor, PowerSeries.constantCoeff_C]
  have hHbar_ne : H.map PowerSeries.constantCoeff ≠ 0 := (hHmon.map _).ne_zero
  have htr : (H.map PowerSeries.constantCoeff).natTrailingDegree = mu := by
    rw [hHbar, hmu, Polynomial.rootMultiplicity_eq_natTrailingDegree, Polynomial.taylor_apply]
  have hres : ∀ j, (IsLocalRing.residue k⟦X⟧) (H.coeff j) = 0 ↔
      (H.map PowerSeries.constantCoeff).coeff j = 0 := by
    intro j
    rw [IsLocalRing.residue_eq_zero_iff, Polynomial.coeff_map, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  set G : (k⟦X⟧)⟦X⟧ := (H : (k⟦X⟧)⟦X⟧) with hGdef
  have hGord : (PowerSeries.map (IsLocalRing.residue k⟦X⟧) G).order = mu := by
    rw [PowerSeries.order_eq_nat]
    constructor
    · rw [PowerSeries.coeff_map, hGdef, Polynomial.coeff_coe, Ne, hres, ← htr]
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hHbar_ne
    · intro i hi
      rw [PowerSeries.coeff_map, hGdef, Polynomial.coeff_coe, hres]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (htr ▸ hi)
  have hGne : PowerSeries.map (IsLocalRing.residue k⟦X⟧) G ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hGord
    exact ENat.top_ne_natCast _ hGord
  have : IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  obtain ⟨f, u, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hGne
  have hfdeg : f.natDegree = mu := by
    rw [hW.natDegree_eq_toNat_order_map, hGord]; rfl
  have hfmon : f.Monic := hW.isDistinguishedAt.monic
  refine ⟨f, hfmon, hfdeg, ?_⟩
  obtain ⟨v, hv⟩ := hW.isUnit.exists_right_inv
  set r := H %ₘ f with hrdef
  set q := H /ₘ f with hqdef
  have hrq : r + f * q = H := Polynomial.modByMonic_add_div H f
  have hG : G = (f : (k⟦X⟧)⟦X⟧) * u := hW.eq_mul
  have hr_eq : (r : (k⟦X⟧)⟦X⟧) = G * (v * (u - (q : (k⟦X⟧)⟦X⟧))) := by
    have h1 : (r : (k⟦X⟧)⟦X⟧) = G - (f : (k⟦X⟧)⟦X⟧) * (q : (k⟦X⟧)⟦X⟧) := by
      rw [hGdef, ← hrq, Polynomial.coe_add, Polynomial.coe_mul]; ring
    rw [h1]
    linear_combination (1 - v * u + v * (q : (k⟦X⟧)⟦X⟧)) * hG +
      ((f : (k⟦X⟧)⟦X⟧) * (q : (k⟦X⟧)⟦X⟧) - (f : (k⟦X⟧)⟦X⟧) * u) * hv
  have hd1 : (r : (k⟦X⟧)⟦X⟧).IsWeierstrassDivision G (v * (u - (q : (k⟦X⟧)⟦X⟧))) 0 := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [hr_eq, Polynomial.coe_zero, add_zero]
  have hd2 : (r : (k⟦X⟧)⟦X⟧).IsWeierstrassDivision G 0 r := by
    refine ⟨?_, ?_⟩
    · change r.degree < (((PowerSeries.map (IsLocalRing.residue k⟦X⟧) G).order.toNat : ℕ) : WithBot ℕ)
      rw [hGord, ENat.toNat_natCast, ← hfdeg, ← Polynomial.degree_eq_natDegree hfmon.ne_zero]
      exact Polynomial.degree_modByMonic_lt H hfmon
    · rw [mul_zero, zero_add]
  have hr0 : r = 0 := by
    rw [(PowerSeries.IsWeierstrassDivision.unique hGne hd2).2,
      ← (PowerSeries.IsWeierstrassDivision.unique hGne hd1).2]
  exact ⟨q, by rw [← hrq, hr0, zero_add]⟩

theorem exists_newtonPuiseux_root {k : Type} [Field k] [IsAlgClosed k] [CharZero k] :
    ∀ (n : ℕ) (g : k⟦X⟧[X]), g.Monic → g.natDegree = n → 0 < n →
      ∃ (e : ℕ) (he : e ≠ 0) (r : k⟦X⟧), g.eval₂ (ex e he) r = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg hdeg hpos
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set t : k⟦X⟧ := -(PowerSeries.C ((m + 1 : ℕ) : k)⁻¹ * g.coeff m) with ht
  set g1 := Polynomial.taylor t g with hg1
  have hg1m : g1.Monic := by rw [hg1, Polynomial.taylor_apply]; exact hg.comp_X_add_C _
  have hg1d : g1.natDegree = m + 1 := by rw [hg1, Polynomial.natDegree_taylor, hdeg]
  have hg1c : g1.coeff m = 0 := by
    rw [hg1, tschirnhaus_taylor_coeff g t m hdeg hg, ht]
    have hinv : ((m + 1 : ℕ) : k⟦X⟧) * PowerSeries.C ((m + 1 : ℕ) : k)⁻¹ = 1 := by
      rw [← map_natCast (PowerSeries.C (R := k)), ← map_mul,
        mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), map_one]
    linear_combination (-(g.coeff m)) * hinv
  suffices h1 : ∃ (e : ℕ) (he : e ≠ 0) (r : k⟦X⟧), g1.eval₂ (ex e he) r = 0 by
    obtain ⟨e, he, r, hr⟩ := h1
    exact ⟨e, he, r + ex e he t, by rw [← eval₂_taylor]; exact hr⟩
  have hlead : g1.coeff (m + 1) = 1 := by rw [← hg1d]; exact hg1m.coeff_natDegree
  by_cases hz : ∀ i < m + 1, g1.coeff i = 0
  · have hX : g1 = Polynomial.X ^ (m + 1) := by
      refine Polynomial.ext fun i => ?_
      rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy i (m + 1) with h | h | h
      · rw [hz i h, if_neg (by omega)]
      · subst h; rw [if_pos rfl, hlead]
      · rw [if_neg (by omega)]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := g1) (by rw [hg1d]; omega)
    refine ⟨1, one_ne_zero, 0, ?_⟩
    rw [hX]; simp
  push Not at hz
  set Sset := (Finset.range (m + 1)).filter (fun i => g1.coeff i ≠ 0) with hSset
  have hSne : Sset.Nonempty := by
    obtain ⟨i, hi, hne⟩ := hz
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hne⟩⟩
  obtain ⟨i0, hi0S, hmin⟩ := Finset.exists_min_image Sset
    (fun i => ((g1.coeff i).order.toNat : ℚ) / ((m + 1 - i : ℕ) : ℚ)) hSne
  rw [hSset, Finset.mem_filter, Finset.mem_range] at hi0S
  obtain ⟨hyp421, hyp422⟩ := hi0S
  set p := (g1.coeff i0).order.toNat with hp
  set q := m + 1 - i0 with hq
  have hqpos : 0 < q := by omega
  have hq0 : q ≠ 0 := by omega
  have hdiv : ∀ i, i ≤ m + 1 → ∃ c : k⟦X⟧,
      PowerSeries.expand q hq0 (g1.coeff i) = PowerSeries.X ^ (p * (m + 1 - i)) * c := by
    intro i hi
    refine PowerSeries.X_pow_dvd_iff.2 (fun j hj => ?_)
    rw [PowerSeries.coeff_expand]
    split_ifs with hqj
    · by_cases hci : g1.coeff i = 0
      · rw [hci, map_zero]
      · have hilt : i < m + 1 := by
          rcases Nat.lt_or_ge i (m + 1) with h | h
          · exact h
          · exfalso
            have : m + 1 - i = 0 := by omega
            rw [this, mul_zero] at hj
            exact Nat.not_lt_zero _ hj
        have hiS : i ∈ Sset := by
          rw [hSset, Finset.mem_filter, Finset.mem_range]; exact ⟨hilt, hci⟩
        have hle := hmin i hiS
        have hpos1 : (0 : ℚ) < ((m + 1 - i0 : ℕ) : ℚ) := by exact_mod_cast hqpos
        have hpos2 : (0 : ℚ) < ((m + 1 - i : ℕ) : ℚ) := by
          have : 0 < m + 1 - i := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ hpos1 hpos2] at hle
        have hle' : p * (m + 1 - i) ≤ (g1.coeff i).order.toNat * q := by
          rw [hp, hq]; exact_mod_cast hle
        have hjq : j / q < (g1.coeff i).order.toNat := by
          rw [Nat.div_lt_iff_lt_mul hqpos]; omega
        apply PowerSeries.coeff_of_lt_order
        have hfin : (g1.coeff i).order ≠ ⊤ :=
          (PowerSeries.order_finite_iff_ne_zero.2 hci).ne
        rw [← ENat.natCast_toNat hfin]
        exact_mod_cast hjq
    · rfl
  choose! b hb using hdiv
  set h : k⟦X⟧[X] := ∑ i ∈ Finset.range (m + 2), Polynomial.C (b i) * Polynomial.X ^ i with hhdef
  have hcoeff : ∀ j, h.coeff j = if j < m + 2 then b j else 0 := by
    intro j
    rw [hhdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hbtop : b (m + 1) = 1 := by
    have := hb (m + 1) le_rfl
    rw [hlead, map_one, Nat.sub_self, mul_zero, pow_zero, one_mul] at this
    exact this.symm
  have hhd_le : h.natDegree ≤ m + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, if_neg]
    have : m + 1 < N := by exact_mod_cast hN
    omega
  have hhc_top : h.coeff (m + 1) = 1 := by rw [hcoeff, if_pos (by omega), hbtop]
  have hhm : h.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one (m + 1) hhd_le hhc_top
  have hhd : h.natDegree = m + 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hhd_le (by rw [hhc_top]; exact one_ne_zero)
  have exists_pow_mul_mem₂ : ∀ (e : ℕ) (he : e ≠ 0) (y : k⟦X⟧),
      g1.eval₂ ((ex e he).comp (ex q hq0)) (ex e he (PowerSeries.X ^ p) * y) =
        ex e he (PowerSeries.X ^ (p * (m + 1))) * h.eval₂ (ex e he) y := by
    intro e he y
    rw [Polynomial.eval₂_eq_sum_range, hg1d, Polynomial.eval₂_eq_sum_range, hhd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m + 1 := by rw [Finset.mem_range] at hi; omega
    rw [hcoeff, if_pos (by omega), RingHom.comp_apply, ex_apply q, hb i hi']
    rw [map_mul, mul_pow, ← map_pow, ← pow_mul]
    have hsplit : p * (m + 1) = p * (m + 1 - i) + p * i := by
      rw [← mul_add, Nat.sub_add_cancel hi']
    rw [hsplit, pow_add, map_mul]
    ring
  have hbm : b m = 0 := by
    have := hb m (by omega)
    rw [hg1c, map_zero, show m + 1 - m = 1 by omega, mul_one] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · exact absurd h0 (pow_ne_zero _ PowerSeries.X_ne_zero)
    · exact h0
  have hbi0 : PowerSeries.constantCoeff (b i0) ≠ 0 := by
    have h0 := hb i0 (by omega)
    rw [← hq] at h0
    have h1 := congrArg (PowerSeries.coeff (p * q)) h0
    rw [PowerSeries.coeff_expand, if_pos (dvd_mul_left q p), Nat.mul_div_cancel p hqpos,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, hp]
    exact PowerSeries.coeff_order hyp422
  set hbar := h.map PowerSeries.constantCoeff with hhbar
  have hbarm : hbar.Monic := hhm.map _
  have hbard : hbar.natDegree = m + 1 := by rw [hhbar, hhm.natDegree_map, hhd]
  have hbarc : hbar.coeff m = 0 := by
    rw [hhbar, Polynomial.coeff_map, hcoeff, if_pos (by omega), hbm, map_zero]
  have hbari0 : hbar.coeff i0 ≠ 0 := by
    rw [hhbar, Polynomial.coeff_map, hcoeff, if_pos (by omega)]; exact hbi0
  obtain ⟨c, hc1, hc2⟩ := exists_mult hbar m hbarm hbard hbarc i0 hyp421 hbari0
  obtain ⟨f, hfm, hfd, hfdvd⟩ := weier_step h hhm c
  rw [← hhbar] at hfd
  obtain ⟨e, he, x, hx⟩ := ih _ hc2 f hfm hfd hc1
  obtain ⟨w, hw⟩ := hfdvd
  have hH : (Polynomial.taylor (PowerSeries.C c) h).eval₂ (ex e he) x = 0 := by
    rw [hw, Polynomial.eval₂_mul, hx, zero_mul]
  rw [eval₂_taylor] at hH
  refine ⟨q * e, mul_ne_zero hq0 he,
    ex e he (PowerSeries.X ^ p) * (x + ex e he (PowerSeries.C c)), ?_⟩
  rw [← ex_ex e q he hq0, exists_pow_mul_mem₂, hH, mul_zero]

end NewtonPuiseuxRoot
end ArtinAllFieldsProofs.ArcExistence
