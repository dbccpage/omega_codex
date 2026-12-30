import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.StepIndexP
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial

noncomputable section
attribute [-instance] UniformSpace.Completion.instSMul
variable {p : ℕ} [hp : Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem norm_prime_choose_le_inv_prime (m : ℕ) (h1 : 1 ≤ m) (h2 : m < p) :
    ‖((p.choose m : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) h2
  rw [hc, Nat.cast_mul, norm_mul, padicComplex_norm_prime₄]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem norm_add_one_pow_prime_sub_le₂ {s : ℂ_[p]} (h : ‖s‖ ≤ 1) : ‖(s + 1) ^ p - (s ^ p + 1)‖ ≤ (p : ℝ)⁻¹ * ‖s‖ := by
  have e : (s + 1) ^ p - (s ^ p + 1) = ∑ m ∈ Finset.range (p - 1), (p.choose (m + 1) : ℂ_[p]) * s ^ (m + 1) := by
    rw [add_pow, Finset.sum_range_succ, show Finset.range p = Finset.range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.out.one_le], Finset.sum_range_succ']
    simp [mul_comm]
    ring
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul (norm_prime_choose_le_inv_prime _ (by omega) (by have := Finset.mem_range.1 hm; omega)) (pow_le_of_le_one (norm_nonneg _) h m.succ_ne_zero) (by positivity) (by positivity)

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem artinSchreierIndexApprox_holds_atEveryPrime (TP : PreTiltData p Cb) : artinSchreierIndexApproxAtEveryPrime TP := by
  intro hp2 H H' σ hH hc hy0 hP
  obtain ⟨y0, hy0f, hmv⟩ := hy0
  have hc' := hc
  obtain ⟨hH'H, hσH, hσm, hn, hrep⟩ := hc
  have hp3 : 2 ≤ p := hp.out.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0R : (0 : ℝ) < p := by linarith
  have hse : ∀ (g : baseGaloisGroup p) (z : Cb), TP.sharp (g • z) = g • TP.sharp z :=
    fun g z => TP.sharp_equiv g z
  have hiso : ∀ (g : baseGaloisGroup p) (z : Cb), ‖g • z‖ = ‖z‖ := fun g z => TP.isom g z
  obtain ⟨X, hX1, hX3⟩ : ∃ X : ℝ, 1 < X ∧ X ^ (8 * p ^ 2) < 2 := ⟨(3 / 2 : ℝ) ^ (((8 * p ^ 2 : ℕ) : ℝ)⁻¹), Real.one_lt_rpow (by norm_num) (by positivity), by
    rw [Real.rpow_inv_natCast_pow (by norm_num) (by positivity)]; norm_num⟩
  have hXN : ∀ N ≤ 8 * p ^ 2, X ^ N < 2 := fun N hN =>
    lt_of_le_of_lt (pow_le_pow_right₀ hX1.le hN) hX3
  have hX2 : X < 2 := pow_one X ▸ hXN 1 (by nlinarith)
  obtain ⟨k, hkX⟩ := invNormEpsSubOne_small TP hX1
  set B := invNormEpsSubOne TP k with hBdef
  have hB1 : 1 ≤ B := (invNormEpsSubOne_spec TP k).1.le
  have hB3 : ∀ N ≤ 8 * p ^ 2, B ^ N < 2 := fun N hN =>
    lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) hkX N) (hXN N hN)
  have hpp : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  have hBp : B < p := by linarith [pow_one B, hB3 1 (by omega)]
  have hRH : hasRelSharpApproxWith TP H B := relB_of_P TP k hH hP
  have hRB : hasRelSharpApproxWith TP ⊥ B := relB_of_P TP k bot_le (hasSharpApproxModP_bot TP)
  have hη1 : B / p < 1 := by rw [div_lt_one hp0R]; exact hBp
  have hη0 : 0 ≤ B / p := by positivity
  have hpC0 : (p : ℂ_[p]) ≠ 0 := by
    intro h
    have := padicComplex_norm_prime₄ (p := p)
    rw [h, norm_zero] at this
    have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨ζ0, hζ0⟩ := padicComplex_exists_isPrimitiveRoot (p := p) hp.out.pos
  have hζ0fix : ∀ g ∈ H, g • ζ0 = ζ0 := fun g hg => smul_eq_of_pow_prime_eq_one_of_mem_ker hζ0.pow_eq_one (hH hg)
  have hy0m : (σ ^ p) • y0 = y0 := hy0f _ hσm
  obtain ⟨i, hi0, hip, hci⟩ : ∃ i, 0 < i ∧ i < p ∧ eigenComponent σ ζ0 p i y0 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hmv
    have hs := eigenComponent_sum (σ := σ) hp.out.pos hpC0 hζ0 y0
    rw [Finset.sum_eq_single 0 (fun j hj hj0 => hno j (Nat.pos_of_ne_zero hj0)
      (Finset.mem_range.1 hj)) (fun h => absurd (Finset.mem_range.2 hp.out.pos) h)] at hs
    have he := eigenComponent_eigen (σ := σ) (m := p) hζ0.pow_eq_one (hζ0fix σ hσH) hy0m 0
    rw [pow_zero, one_mul, hs] at he
    exact he
  set α := eigenComponent σ ζ0 p i y0 with hαdef
  set ξ := ζ0 ^ i with hξdef
  have hξ : IsPrimitiveRoot ξ p := hζ0.pow_of_coprime i
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hi0 hip)))
  have hξfix : ∀ g ∈ H, g • ξ = ξ := fun g hg => smul_eq_of_pow_prime_eq_one_of_mem_ker hξ.pow_eq_one (hH hg)
  have hσα : σ • α = ξ * α := eigenComponent_eigen hζ0.pow_eq_one (hζ0fix σ hσH) hy0m i
  have hαf : isFixedBySubgroup p H' α :=
    eigenComponent_fix hσH hn (fun h hh => hζ0fix h (hH'H hh)) hy0f i
  have hα0 : α ≠ 0 := hci
  have hξ1 : ξ ≠ 1 := hξ.ne_one hp.out.one_lt
  obtain ⟨hL1, hLb, hLp⟩ := norm_sub_one_of_pow_prime_eq_one hξ.pow_eq_one hξ1
  set l := ξ - 1 with hldef
  set L := ‖l‖ with hLdef
  have hl0 : l ≠ 0 := sub_ne_zero.2 hξ1
  have hL0 : 0 < L := norm_pos_iff.2 hl0
  have hlfix : ∀ g ∈ H, g • l = l := fun g hg => by rw [hldef, smul_sub, hξfix g hg, smul_one]
  have hp1 : p - 1 ≠ 0 := by omega
  have hN2 : L * B ^ (p - 1) < 1 := by
    apply lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one
    rw [one_pow, mul_pow, hLp, ← pow_mul]
    have := hB3 ((p - 1) * (p - 1)) (by
      have h1 : (p - 1) * (p - 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      have h2 : p * p = p ^ 2 := (sq p).symm
      omega)
    rw [inv_mul_lt_iff₀ hp0R, mul_one]
    linarith
  have hLpow : L ^ p = L ^ (p - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have hBL : 1 ≤ B / L := by rw [le_div_iff₀ hL0, one_mul]; linarith
  obtain ⟨Λ, hΛ0, hΛe⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ Λ ^ p = B / L := ⟨(B / L) ^ ((p : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by positivity) hp.out.ne_zero⟩
  have hΛ1 : 1 ≤ Λ := (one_le_pow_iff_of_nonneg hΛ0 hp.out.ne_zero).1 (hΛe ▸ hBL)
  have hΛB : Λ ≤ B / L := hΛe ▸ le_self_pow₀ hΛ1 hp.out.ne_zero
  have hN1 : B / p * Λ < 1 := by
    apply lt_of_pow_lt_pow_left₀ p zero_le_one
    have h1 : (p : ℝ)⁻¹ ≤ L := hLp ▸ pow_le_of_le_one hL0.le hL1.le hp1
    have h2 : (p : ℝ) ^ 2 * (p : ℝ)⁻¹ ≤ p ^ p * L := mul_le_mul (pow_le_pow_right₀ (by linarith) hp3) h1 (by positivity) (by positivity)
    rw [sq, mul_inv_cancel_right₀ hp0R.ne'] at h2
    rw [one_pow, mul_pow, hΛe, div_pow, div_mul_div_comm, ← pow_succ, div_lt_one (by positivity)]
    linarith [hB3 (p + 1) (by omega)]
  have hΛp : Λ < p := by
    rw [div_mul_eq_mul_div, div_lt_one hp0R] at hN1
    exact (le_mul_of_one_le_left hΛ0 hB1).trans_lt hN1
  have htp : (Λ * L) ^ p = B / p := by rw [mul_pow, hΛe, hLpow, hLp]; field_simp
  have ht2 : B / p * (B / p) ≤ Λ * (L / p) := by
    have t0 : 0 ≤ Λ * L := by positivity
    have t1 : Λ * L ≤ 1 := (pow_le_one_iff_of_nonneg t0 hp.out.ne_zero).1 (htp ▸ hη1.le)
    have t2 : B / p ≤ (Λ * L) ^ 2 := htp ▸ pow_le_pow_of_le_one t0 t1 hp3
    have t3 : (B / p * B) ^ 2 ≤ B / p := by
      rw [show (B / p * B) ^ 2 = B / p * (B ^ 3 / p) by ring]
      exact mul_le_of_le_one_right hη0 ((div_le_one hp0R).2 (by linarith [hB3 3 (by omega)]))
    have := le_of_pow_le_pow_left₀ two_ne_zero t0 (t3.trans t2)
    rw [← mul_div_assoc, ← mul_div_assoc Λ]
    exact div_le_div_of_nonneg_right this hp0R.le
  set a := α ^ p with hadef
  have haf : isFixedBySubgroup p H a := by
    refine fixH_of (m := p) hc' (fun h hh => ?_) ?_
    · rw [hadef, smul_pow', hαf h hh]
    · rw [hadef, smul_pow', hσα, mul_pow, hξ.pow_eq_one, one_mul]
  have ha0 : a ≠ 0 := pow_ne_zero _ hα0
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
  obtain ⟨x, hxf, hx⟩ := hRH a haf
  have hxn : ‖TP.sharp x‖ = ‖a‖ := norm_eq_of_norm_sub_le_mul_norm hη1 hx
  have hsx0 : TP.sharp x ≠ 0 := by intro h; rw [h, norm_zero] at hxn; linarith
  set x1 := (iterateFrobeniusEquiv Cb p 1).symm x with hyp517
  have hx1p : x1 ^ p = x := by have := iterateFrobeniusEquiv_symm_pow_eq (p := p) 1 x; rwa [pow_one] at this
  have hx1f : isFixedBySubgroup p H x1 := by
    intro g hg; rw [hyp517, smul_iterateFrobeniusEquiv_symm, hxf g hg]
  set β := TP.sharp x1 with hβdef
  have hβp : β ^ p = TP.sharp x := by rw [hβdef, ← map_pow, hx1p]
  have hβ0 : β ≠ 0 := by intro h; apply hsx0; rw [← hβp, h, zero_pow hp.out.ne_zero]
  have hβf : ∀ g ∈ H, g • β = β := fun g hg => sharp_fix TP hx1f g hg
  obtain ⟨α', hα'f, hσα', hα'p, hbn⟩ : ∃ α' : ℂ_[p], isFixedBySubgroup p H' α' ∧ σ • α' = ξ * α' ∧ (∀ g ∈ H, g • α' ^ p = α' ^ p) ∧ ‖α' ^ p - 1‖ ≤ Λ * (L / p) := by
    have z1 : isFixedBySubgroup p H (a / TP.sharp x - 1) := fun g hg => by rw [smul_sub, smul_div₀', haf g hg, sharp_fix TP hxf g hg, smul_one]
    have z2 : ‖a / TP.sharp x - 1‖ ≤ B / p := by
      have e : a / TP.sharp x - 1 = -((TP.sharp x - a) / TP.sharp x) := by field_simp; ring
      rw [e, norm_neg, norm_div, hxn, div_le_iff₀ han]
      exact hx
    obtain ⟨y, yf, hy⟩ := hRH _ z1
    obtain ⟨s, sp, sf⟩ : ∃ s : ℂ_[p], s ^ p = TP.sharp y ∧ ∀ g ∈ H, g • s = s := ⟨TP.sharp ((iterateFrobeniusEquiv Cb p 1).symm y), by
      have := iterateFrobeniusEquiv_symm_pow_eq (p := p) 1 y
      rw [pow_one] at this
      rw [← map_pow, this], fun g hg => sharp_fix TP (fun g hg => by rw [smul_iterateFrobeniusEquiv_symm, yf g hg]) g hg⟩
    have s1 : ‖s‖ ^ p ≤ B / p := by rw [← norm_pow, sp]; exact (norm_le_of_norm_sub_le_mul_norm hη1.le hy).trans z2
    have s2 : ‖s‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (s1.trans_lt hη1)
    have s3 : ‖s‖ ≤ Λ * L := le_of_pow_le_pow_left₀ hp.out.ne_zero (by positivity) (htp ▸ s1)
    have s4 : ‖s + 1‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact s2.ne), norm_one, max_eq_right s2.le]
    have s5 : s + 1 ≠ 0 := norm_pos_iff.1 (s4 ▸ one_pos)
    have s6 : ∀ g ∈ H, g • (s + 1) = s + 1 := fun g hg => by rw [smul_add, sf g hg, smul_one]
    refine ⟨α / β / (s + 1), fun h hh => by rw [smul_div₀', smul_div₀', hαf h hh, hβf h (hH'H hh), s6 h (hH'H hh)], by rw [smul_div₀', smul_div₀', hσα, hβf σ hσH, s6 σ hσH, mul_div_assoc, mul_div_assoc],
      fun g hg => by rw [div_pow, div_pow, hβp, smul_div₀', smul_div₀', haf g hg, sharp_fix TP hxf g hg, smul_pow', s6 g hg], ?_⟩
    rw [div_pow, div_pow, hβp, div_sub_one (pow_ne_zero _ s5), norm_div, norm_pow, s4, one_pow, div_one,
      show α ^ p / TP.sharp x - (s + 1) ^ p = -(TP.sharp y - (a / TP.sharp x - 1)) + -((s + 1) ^ p - (s ^ p + 1)) by rw [sp]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_neg]
    · exact hy.trans ((mul_le_mul_of_nonneg_left z2 hη0).trans ht2)
    · refine (norm_add_one_pow_prime_sub_le₂ s2.le).trans ((mul_le_mul_of_nonneg_left s3 (by positivity)).trans_eq (by ring))
  set w := (α' - 1) / l with hwdef
  have hα'w : α' = 1 + l * w := by rw [hwdef]; field_simp; ring
  set c := ((1 + l * w) ^ p - 1) / l ^ p with hcdef
  have hcf : isFixedBySubgroup p H c := by
    intro g hg
    rw [hcdef, ← hα'w, smul_div₀', smul_sub, hα'p g hg, smul_one, smul_pow', hlfix g hg]
  have hlp : ‖l ^ p‖ = L / p := by
    rw [norm_pow, hLpow, hLp]; ring
  have hcn : ‖c‖ ≤ Λ := by
    rwa [hcdef, ← hα'w, norm_div, hlp, div_le_iff₀ (by positivity)]
  obtain ⟨hκ, hTc⟩ := artinSchreier_estimate hl0 hL1 hLb hLp w
  set T := max 1 ‖w‖ with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hwT : ‖w‖ ≤ T := le_max_right _ _
  have hTp : T ^ p ≤ Λ := hTc.trans (max_le hΛ1 hcn)
  have hTΛ : T ≤ Λ := (le_self_pow₀ hT1 hp.out.ne_zero).trans hTp
  have hTlt : T < p := lt_of_le_of_lt hTΛ hΛp
  have hLT : L * T ^ (p - 1) < 1 := by
    apply lt_of_pow_lt_pow_left₀ p zero_le_one
    rw [one_pow, mul_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul]
    calc L ^ p * (T ^ p) ^ (p - 1) ≤ L ^ p * (B / L) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hTp.trans hΛB) _) (by positivity)
      _ = L * B ^ (p - 1) := by
          rw [div_pow, hLpow]
          have : L ^ (p - 1) ≠ 0 := pow_ne_zero _ hL0.ne'
          field_simp
      _ < 1 := hN2
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hpq : ∀ z : ℂ_[p], z ^ p = z ^ (q + 2) := fun z => congrArg (fun n => z ^ n) hq
  have hpc : ((q + 2 : ℕ) : ℂ_[p]) = (p : ℂ_[p]) := by rw [← hq]
  obtain ⟨cb, hcbf, hcb⟩ := hRH c hcf
  obtain ⟨W0, -, hW0⟩ := hRB w (fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul])
  set u := TP.sharp W0 with hudef
  obtain ⟨e2, hBΛ⟩ : ∃ e2, B / p * Λ = e2 := ⟨_, rfl⟩
  have he2_1 : e2 < 1 := hBΛ ▸ hN1
  have he2_0 : 0 ≤ e2 := hBΛ ▸ mul_nonneg hη0 hΛ0
  have hD : ‖u - w‖ ≤ B / p * T := hW0.trans (mul_le_mul_of_nonneg_left hwT hη0)
  have hDe2 : B / p * T ≤ e2 := hBΛ ▸ mul_le_mul_of_nonneg_left hTΛ hη0
  have hcbc : ‖TP.sharp cb - c‖ ≤ e2 :=
    hcb.trans (hBΛ ▸ mul_le_mul_of_nonneg_left hcn hη0)
  have hcbn : ‖cb‖ ≤ Λ := by rw [← TP.sharp_norm]; exact (norm_le_of_norm_sub_le_mul_norm hη1.le hcb).trans hcn
  have hun : ‖u‖ ≤ T := by
    have e : u = w + (u - w) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hwT (hD.trans (hDe2.trans (he2_1.le.trans hT1))))
  have hW0n : ‖W0‖ ≤ T := by rw [← TP.sharp_norm]; exact hun
  have hupw : ‖u ^ p - w ^ p‖ ≤ e2 := by
    set d := u - w with hddef
    have hdT : ‖d‖ ≤ T := hD.trans (hDe2.trans (he2_1.le.trans hT1))
    have ht := add_pow_eq_taylor_powTaylorRemainder w d q
    rw [show w + d = u by rw [hddef]; ring, hpc] at ht
    rw [hpq, hpq, ht]
    have e : w ^ (q + 2) + (p : ℂ_[p]) * w ^ (q + 1) * d + d ^ 2 * powTaylorRemainder w d q - w ^ (q + 2) =
        (p : ℂ_[p]) * w ^ (q + 1) * d + d ^ 2 * powTaylorRemainder w d q := by ring
    rw [e]
    have htq : ‖powTaylorRemainder w d q‖ ≤ T ^ q := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h3 : ‖(((q + 2).choose (j + 2) : ℕ) : ℂ_[p])‖ ≤ 1 :=
        IsUltrametricDist.norm_natCast_le_one _ _
      calc ‖d‖ ^ j * ‖w‖ ^ (q - j) * ‖(((q + 2).choose (j + 2) : ℕ) : ℂ_[p])‖
          ≤ T ^ j * T ^ (q - j) * 1 := by gcongr
        _ = T ^ q := by rw [mul_one, ← pow_add]; congr 1; omega
    have hTq : T ^ (q + 2) = T ^ p := by rw [hq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul, padicComplex_norm_prime₄, norm_pow]
      calc (p : ℝ)⁻¹ * ‖w‖ ^ (q + 1) * ‖d‖ ≤ (p : ℝ)⁻¹ * T ^ (q + 1) * (B / p * T) := by
            gcongr
        _ = (p : ℝ)⁻¹ * (B / p * T ^ p) := by rw [← hTq, pow_succ T (q + 1)]; ring
        _ ≤ 1 * (B / p * Λ) := by
            gcongr
            · exact inv_le_one_of_one_le₀ (by linarith)
        _ = e2 := by rw [one_mul, hBΛ]
    · rw [norm_mul, norm_pow]
      calc ‖d‖ ^ 2 * ‖powTaylorRemainder w d q‖ ≤ (B / p * T) ^ 2 * T ^ q := by gcongr
        _ = B / p * (B / p * T ^ p) := by rw [← hTq]; ring
        _ ≤ 1 * (B / p * Λ) := by gcongr
        _ = e2 := by rw [one_mul, hBΛ]
  obtain ⟨s0, -, overlap_one_tmul_smul, hs02⟩ := exists_fixed_norm_between_invNormEpsSubOne_mul TP k (lt_of_lt_of_le zero_lt_one hΛ1)
  have hs0m : max 1 ‖s0‖ = ‖s0‖ := max_eq_right (hΛ1.trans overlap_one_tmul_smul)
  have hs0e : max 1 ‖s0‖ * (p : ℝ)⁻¹ ≤ e2 := by
    rw [hs0m, ← hBΛ]
    calc ‖s0‖ * (p : ℝ)⁻¹ ≤ B * Λ * (p : ℝ)⁻¹ := by gcongr
      _ = B / p * Λ := by ring
  set A := W0 ^ p - W0 with hAdef
  have hTTp : T ≤ T ^ p := le_self_pow₀ hT1 hp.out.ne_zero
  have hW0p : ‖W0 ^ p‖ ≤ Λ := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hW0n p).trans hTp
  have hAn : ‖A‖ ≤ Λ := by
    rw [hAdef, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hW0p (by rw [norm_neg]; exact hW0n.trans hTΛ))
  set r := cb - A with hrdef
  have hrn0 : ‖r‖ ≤ Λ := by
    rw [hrdef, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcbn (by rw [norm_neg]; exact hAn))
  have hle0 : ∀ {z : Cb}, ‖z‖ ≤ Λ → ‖z‖ ≤ max 1 ‖s0‖ := fun h => h.trans (overlap_one_tmul_smul.trans (le_max_right _ _))
  have heA := sharp_add_sc TP (hle0 hAn) (hle0 (hW0n.trans hTΛ)) (s := s0)
  have her := sharp_add_sc TP (hle0 hrn0) (hle0 hAn) (s := s0)
  rw [hAdef, sub_add_cancel, map_pow] at heA
  rw [hrdef, sub_add_cancel] at her
  set ρ := max e2 (L * T ^ (p - 1)) with hρdef
  have hρ1 : ρ < 1 := max_lt he2_1 hLT
  have hκ' : ‖c - (w ^ p - w)‖ ≤ ρ := by
    have hκc : ‖w ^ p - w - c‖ ≤ L * T ^ (p - 1) := hκ
    have e : c - (w ^ p - w) = -(w ^ p - w - c) := by ring
    rw [e, norm_neg]; exact hκc.trans (le_max_right _ _)
  have hrn : ‖r‖ ≤ ρ := by
    rw [← TP.sharp_norm]
    have e : TP.sharp r = (TP.sharp cb - c) + (c - (w ^ p - w)) + -(u ^ p - w ^ p) + (u - w) +
        (TP.sharp (W0 ^ p) - TP.sharp (W0 ^ p - W0) - TP.sharp W0) * 0 +
        ((u ^ p - TP.sharp (W0 ^ p - W0) - u) - (TP.sharp cb - TP.sharp r - TP.sharp (W0 ^ p - W0))) := by
      rw [hudef]; ring
    rw [e]
    have h1 : ‖TP.sharp cb - c‖ ≤ ρ := hcbc.trans (le_max_left _ _)
    have h3 : ‖-(u ^ p - w ^ p)‖ ≤ ρ := by rw [norm_neg]; exact hupw.trans (le_max_left _ _)
    have h4 : ‖u - w‖ ≤ ρ := (hD.trans hDe2).trans (le_max_left _ _)
    have h5 : ‖(TP.sharp (W0 ^ p) - TP.sharp (W0 ^ p - W0) - TP.sharp W0) * 0‖ ≤ ρ := by
      rw [mul_zero, norm_zero]; exact he2_0.trans (le_max_left _ _)
    have h6 : ‖(u ^ p - TP.sharp (W0 ^ p - W0) - u) -
        (TP.sharp cb - TP.sharp r - TP.sharp (W0 ^ p - W0))‖ ≤ ρ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (heA.trans hs0e).trans (le_max_left _ _)
      · rw [norm_neg]; exact (her.trans hs0e).trans (le_max_left _ _)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h6)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h5)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h4)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hκ')
  obtain ⟨v, hv, hvn⟩ := as_series (p := p) (lt_of_le_of_lt hrn hρ1)
  set W := W0 + v with hWdef
  have hWAS : W ^ p - W = cb := by
    rw [hWdef, add_pow_char, hrdef] at *
    linear_combination hv
  have hvW : ‖v‖ ≤ max 1 ‖W0‖ := (hvn.trans (hrn.trans hρ1.le)).trans (le_max_left _ _)
  have hW0m : max 1 ‖W0‖ ≤ T := max_le hT1 hW0n
  have heW := sharp_add_sc TP (le_max_right 1 ‖W0‖) hvW (s := W0)
  set ω := max ρ (T / p) with hωdef
  have hω1 : ω < 1 := max_lt hρ1 (by rw [div_lt_one hp0R]; exact hTlt)
  have hWw : ‖TP.sharp W - w‖ ≤ ω := by
    have e : TP.sharp W - w = (u - w) + TP.sharp v + (TP.sharp (W0 + v) - TP.sharp W0 - TP.sharp v) := by
      rw [hWdef, hudef]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact ((hD.trans hDe2).trans (le_max_left _ _)).trans (le_max_left _ _)
      · rw [TP.sharp_norm]; exact ((hvn.trans hrn)).trans (le_max_left _ _)
    · refine heW.trans ?_
      calc max 1 ‖W0‖ * (p : ℝ)⁻¹ ≤ T * (p : ℝ)⁻¹ := by gcongr
        _ ≤ ω := by rw [← div_eq_mul_inv]; exact le_max_right _ _
  have hWn : ‖W‖ ≤ T := by
    rw [← TP.sharp_norm]
    have e : TP.sharp W = w + (TP.sharp W - w) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hwT (hWw.trans (hω1.le.trans hT1)))
  have hσw : σ • w = w + α' := by
    rw [hwdef, smul_div₀', smul_sub, smul_one, hσα', hlfix σ hσH]
    have hξl : ξ = l + 1 := by rw [hldef]; ring
    rw [hξl]; field_simp; ring
  have hwf : ∀ h ∈ H', h • w = w := by
    intro h hh; rw [hwdef, smul_div₀', smul_sub, smul_one, hα'f h hh, hlfix h (hH'H hh)]
  have hσjw : ∀ j : ℕ, (σ ^ j) • w = w + α' * ∑ i ∈ Finset.range j, ξ ^ i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hS : σ • (∑ i ∈ Finset.range j, ξ ^ i) = ∑ i ∈ Finset.range j, ξ ^ i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [smul_pow', hξfix σ hσH])
      have e : ∑ i ∈ Finset.range (j + 1), ξ ^ i = ξ * ∑ i ∈ Finset.range j, ξ ^ i + 1 := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => pow_succ' ξ i)
      rw [pow_succ', mul_smul, ih, smul_add, hσw, smul_mul', hσα', hS, e]
      ring
  have hξi : ∀ i : ℕ, ‖ξ ^ i - 1‖ ≤ L := by
    intro i
    have := norm_pow_sub_pow_le_mul_norm (u := ξ) (a := 1) hL0.le hL1.le (by rw [norm_one, mul_one]) i
    rwa [one_pow, norm_one, mul_one] at this
  have hξn : ‖ξ‖ = 1 := normedField_norm_eq_one_of_pow_eq_one hp.out.pos hξ.pow_eq_one
  have hTT : T ≤ T ^ (p - 1) := le_self_pow₀ hT1 hp1
  have hα1 : ‖α' - 1‖ ≤ L * T ^ (p - 1) := by
    rw [hα'w, add_sub_cancel_left, norm_mul]
    exact mul_le_mul_of_nonneg_left (hwT.trans hTT) hL0.le
  set μ := max (L * T ^ (p - 1)) L with hμdef
  have hμ1 : μ < 1 := max_lt hLT hL1
  have hjw : ∀ j : ℕ, ‖(σ ^ j) • w - w - j‖ ≤ μ := by
    intro j
    rw [hσjw j]
    have hSn : ‖∑ i ∈ Finset.range j, ξ ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun i _ => by rw [norm_pow, hξn, one_pow])
    have hSj : ‖∑ i ∈ Finset.range j, ξ ^ i - j‖ ≤ L := by
      have e : ∑ i ∈ Finset.range j, ξ ^ i - j = ∑ i ∈ Finset.range j, (ξ ^ i - 1) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [e]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL0.le (fun i _ => hξi i)
    have e : w + α' * ∑ i ∈ Finset.range j, ξ ^ i - w - j =
        (α' - 1) * ∑ i ∈ Finset.range j, ξ ^ i + (∑ i ∈ Finset.range j, ξ ^ i - j) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hSj.trans (le_max_right _ _)))
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hSn).trans (hα1.trans (le_max_left _ _))
  have hjW : ∀ j, 0 < j → j < p → ‖(σ ^ j) • TP.sharp W - TP.sharp W‖ = 1 := by
    intro j hj0 hjp
    have hjn : ‖(j : ℂ_[p])‖ = 1 := padicComplex_norm_natCast_of_not_dvd (Nat.not_dvd_of_pos_of_lt hj0 hjp)
    have e : (σ ^ j) • TP.sharp W - TP.sharp W = (j : ℂ_[p]) + (((σ ^ j) • w - w - j) +
        ((σ ^ j) • (TP.sharp W - w) - (TP.sharp W - w))) := by rw [smul_sub]; ring
    rw [e, norm_add_dom, hjn]
    rw [hjn]
    refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hjw j).trans
      (le_max_left μ ω)) ?_)) (max_lt hμ1 hω1)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_baseGaloisGroup_smul_eq]; exact hWw.trans (le_max_right _ _)
    · rw [norm_neg]; exact hWw.trans (le_max_right _ _)
  have hWf : isFixedBySubgroup p H' W := by
    intro h hh
    set dW := h • W - W with hdW
    have hdp : dW ^ p = dW := by
      have h1 : (h • W) ^ p - h • W = cb := by
        rw [← smul_pow', ← smul_sub, hWAS, hcbf h (hH'H hh)]
      rw [hdW, sub_pow_char]
      linear_combination h1 - hWAS
    have hdn : ‖dW‖ ≤ max 1 ‖W‖ := by
      rw [hdW, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
        simp only [norm_neg, hiso] <;> exact le_max_right _ _
    have hs := sharp_add_sc TP (le_max_right 1 ‖W‖) hdn (s := W)
    rw [hdW, add_sub_cancel, hse] at hs
    have hd1 : ‖TP.sharp dW‖ ≤ ω := by
      have e : TP.sharp dW = (h • TP.sharp W - TP.sharp W) -
          (h • TP.sharp W - TP.sharp W - TP.sharp (h • W - W)) := by rw [hdW]; ring
      rw [e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have e2 : h • TP.sharp W - TP.sharp W = h • (TP.sharp W - w) - (TP.sharp W - w) := by
          rw [smul_sub, hwf h hh]; ring
        rw [e2, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_baseGaloisGroup_smul_eq]; exact hWw
        · rw [norm_neg]; exact hWw
      · rw [norm_neg]
        refine hs.trans ?_
        calc max 1 ‖W‖ * (p : ℝ)⁻¹ ≤ T * (p : ℝ)⁻¹ := by gcongr; exact max_le hT1 hWn
          _ ≤ ω := by rw [← div_eq_mul_inv]; exact le_max_right _ _
    have hz := eq_zero_of_pow_prime_eq_self_of_norm_lt_one (p := p) hdp (by rw [← TP.sharp_norm]; exact lt_of_le_of_lt hd1 hω1)
    exact sub_eq_zero.1 hz
  have hmove : ∀ τ ∈ H, τ ∉ H' → τ • W ≠ W := by
    intro τ hτ hτ' hWτ
    obtain ⟨j, hjp, hj⟩ := hrep τ hτ
    have hj0 : j ≠ 0 := by
      intro h0; rw [h0, pow_zero, inv_one, one_mul] at hj; exact hτ' hj
    have hτW : τ • W = (σ ^ j) • W := by
      have e : τ = σ ^ j * ((σ ^ j)⁻¹ * τ) := by group
      rw [e, mul_smul, hWf _ hj]
    have h1 := hjW j (Nat.pos_of_ne_zero hj0) hjp
    rw [← hse, ← hτW, hWτ, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  have hXp : X / p < 1 := by
    rw [div_lt_one hp0R]; exact hX2.trans_le (by exact_mod_cast hp.out.two_le)
  obtain ⟨n0, hn0⟩ := exists_le_pow_prime_pow (p := p) hX1 T
  set Wn := (iterateFrobeniusEquiv Cb p n0).symm W with hWndef
  have hWnp : Wn ^ (p ^ n0) = W := iterateFrobeniusEquiv_symm_pow_eq n0 W
  have hWnf : isFixedBySubgroup p H' Wn := fun h hh => by rw [hWndef, smul_iterateFrobeniusEquiv_symm, hWf h hh]
  have hWnX : ‖Wn‖ ≤ X := by
    by_contra hc0
    push Not at hc0
    have h1 : X ^ (p ^ n0) < ‖Wn‖ ^ (p ^ n0) :=
      pow_lt_pow_left₀ hc0 (zero_le_one.trans hX1.le) (pow_ne_zero _ hp.out.ne_zero)
    rw [← norm_pow, hWnp] at h1
    exact absurd (lt_of_lt_of_le h1 (hWn.trans hn0)) (lt_irrefl _)
  set wn := TP.sharp Wn with hwndef
  have hwnX : ‖wn‖ ≤ X := by rw [hwndef, TP.sharp_norm]; exact hWnX
  have hwnf : ∀ h ∈ H', h • wn = wn := fun h hh => sharp_fix TP hWnf h hh
  have hDl : ∀ j, 0 < j → j < p → ‖(σ ^ j) • wn - wn‖ = 1 := by
    intro j hj0 hjp
    have h1 := hjW j hj0 hjp
    set D := (σ ^ j) • W - W with hD
    have hDn : ‖D‖ ≤ max 1 ‖W‖ := by
      rw [hD, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
        simp only [norm_neg, hiso] <;> exact le_max_right _ _
    have hs := sharp_add_sc TP (le_max_right 1 ‖W‖) hDn (s := W)
    rw [hD, add_sub_cancel, hse] at hs
    have hTp' : max 1 ‖W‖ * (p : ℝ)⁻¹ < 1 := by
      calc max 1 ‖W‖ * (p : ℝ)⁻¹ ≤ T * (p : ℝ)⁻¹ := by gcongr; exact max_le hT1 hWn
        _ < 1 := by rw [← div_eq_mul_inv, div_lt_one hp0R]; exact hTlt
    have hDn1 : ‖D‖ = 1 := by
      rw [← TP.sharp_norm]
      have e : TP.sharp D = ((σ ^ j) • TP.sharp W - TP.sharp W) +
          -((σ ^ j) • TP.sharp W - TP.sharp W - TP.sharp D) := by ring
      rw [e, norm_add_dom, h1]
      rw [norm_neg, h1, hD]
      exact lt_of_le_of_lt hs hTp'
    set Dn := (σ ^ j) • Wn - Wn with hDndef
    have hDnp : Dn ^ (p ^ n0) = D := by
      rw [hDndef, sub_pow_char_pow, ← smul_pow', hWnp]
    have hDnn : ‖Dn‖ = 1 := by
      have h2 := congrArg norm hDnp
      rw [norm_pow, hDn1] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 h2
    have hDnm : ‖Dn‖ ≤ max 1 ‖Wn‖ := hDnn.le.trans (le_max_left _ _)
    have hs2 := sharp_add_sc TP (le_max_right 1 ‖Wn‖) hDnm (s := Wn)
    rw [hDndef, add_sub_cancel, hse] at hs2
    have e : (σ ^ j) • wn - wn = TP.sharp Dn +
        ((σ ^ j) • TP.sharp Wn - TP.sharp Wn - TP.sharp Dn) := by rw [hwndef]; ring
    rw [e, norm_add_dom, TP.sharp_norm, hDnn]
    rw [TP.sharp_norm, hDnn, hDndef]
    refine lt_of_le_of_lt hs2 ?_
    calc max 1 ‖Wn‖ * (p : ℝ)⁻¹ ≤ X * (p : ℝ)⁻¹ := by gcongr; exact max_le hX1.le hWnX
      _ < 1 := by rw [← div_eq_mul_inv]; exact hXp
  set t : ℕ → ℂ_[p] := fun j => (σ ^ j) • wn with htdef
  have htd : ∀ j < p, ∀ k < p, j ≠ k → ‖t j - t k‖ = 1 := by
    have key : ∀ j < p, ∀ k, k < j → ‖t j - t k‖ = 1 := by
      intro j hj k hkj
      have e : t j - t k = (σ ^ k) • ((σ ^ (j - k)) • wn - wn) := by
        rw [htdef, smul_sub, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hkj.le]
      rw [e, norm_baseGaloisGroup_smul_eq]
      exact hDl (j - k) (by omega) (by omega)
    intro j hj k hk hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [norm_sub_rev]; exact key k hk j h
    · exact key j hj k h
  have htn : ∀ j < p, ‖t j‖ ≤ X := fun j _ => by rw [htdef]; simp only; rw [norm_baseGaloisGroup_smul_eq]; exact hwnX
  have hinj : Set.InjOn t (Finset.range p : Set ℕ) := by
    intro j hj k hk he
    by_contra hne
    have := htd j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) hne
    rw [he, sub_self, norm_zero] at this
    exact zero_ne_one this
  have htH' : ∀ h ∈ H', ∀ j, h • t j = t j := by
    intro h hh j
    have hc : (σ ^ j)⁻¹ * h * ((σ ^ j)⁻¹)⁻¹ ∈ H' := hn _ (H.inv_mem (H.pow_mem hσH j)) h hh
    rw [inv_inv] at hc
    have e : h * σ ^ j = σ ^ j * ((σ ^ j)⁻¹ * h * σ ^ j) := by group
    rw [htdef]; simp only
    rw [← mul_smul, e, mul_smul, hwnf _ hc]
  have htσ : ∀ j, σ • t j = t (j + 1) := fun j => by
    rw [htdef]; simp only; rw [← mul_smul, ← pow_succ']
  have ht0 : σ • t (p - 1) = t 0 := by
    rw [htσ, Nat.sub_add_cancel hp.out.one_lt.le, htdef]; simp only
    rw [pow_zero, one_smul, hwnf _ hσm]
  have hRH' : hasRelSharpApprox TP H' := by
    intro y hy
    by_cases hy0 : y = 0
    · refine ⟨0, fun g _ => smul_zero g, ?_⟩
      rw [preTiltData_sharp_zero, hy0, sub_zero, norm_zero, mul_zero]
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set vv : ℕ → ℂ_[p] := fun j => (σ ^ j) • y with hvvdef
    have hvvn : ∀ j < p, ‖vv j‖ ≤ ‖y‖ := fun j _ => by rw [hvvdef]; simp only; rw [norm_baseGaloisGroup_smul_eq]
    obtain ⟨hPc, hPd, hPe⟩ := lagrange_interpolate_coeff_bound_degree_eval t vv hX1.le (norm_nonneg _) htn htd hvvn
    set Pol := Lagrange.interpolate (Finset.range p) t vv with hPol
    have hvH' : ∀ h ∈ H', ∀ j, h • vv j = vv j := by
      intro h hh j
      have hc : (σ ^ j)⁻¹ * h * ((σ ^ j)⁻¹)⁻¹ ∈ H' := hn _ (H.inv_mem (H.pow_mem hσH j)) h hh
      rw [inv_inv] at hc
      have e : h * σ ^ j = σ ^ j * ((σ ^ j)⁻¹ * h * σ ^ j) := by group
      rw [hvvdef]; simp only
      rw [← mul_smul, e, mul_smul, hy _ hc]
    have hvσ : ∀ j, σ • vv j = vv (j + 1) := fun j => by
      rw [hvvdef]; simp only; rw [← mul_smul, ← pow_succ']
    have hv0 : σ • vv (p - 1) = vv 0 := by
      rw [hvσ, Nat.sub_add_cancel hp.out.one_lt.le, hvvdef]; simp only
      rw [pow_zero, one_smul, hy _ hσm]
    have hinv : ∀ g : baseGaloisGroup p, (∀ j < p, ∃ j' < p, g • t j' = t j ∧ g • vv j' = vv j) →
        ∀ m, g • Pol.coeff m = Pol.coeff m := by
      intro g hg m
      set φ := MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] g with hφ
      have hφa : ∀ z, φ z = g • z := fun z => rfl
      have hQ : Pol.map φ = Pol := by
        rw [hPol]
        refine (Lagrange.eq_interpolate_of_eval_eq vv hinj ?_ ?_).trans rfl
        · rw [Polynomial.degree_map, Finset.card_range]; exact hPd
        · intro j hj
          obtain ⟨j', hj', h1, h2⟩ := hg j (Finset.mem_range.1 hj)
          rw [← h1, ← hφa, Polynomial.eval_map, Polynomial.eval₂_hom, hPe j' hj', hφa, h2]
      have := congrArg (fun P => Polynomial.coeff P m) hQ
      simp only [Polynomial.coeff_map] at this
      exact this
    have hcH' : ∀ m, isFixedBySubgroup p H' (Pol.coeff m) := fun m h hh =>
      hinv h (fun j hj => ⟨j, hj, htH' h hh j, hvH' h hh j⟩) m
    have hcσ : ∀ m, σ • Pol.coeff m = Pol.coeff m := fun m =>
      hinv σ (fun j hj => by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · exact ⟨p - 1, by omega, by rw [h0]; exact ht0, by rw [h0]; exact hv0⟩
        · exact ⟨j - 1, by omega, by rw [htσ, Nat.sub_add_cancel hpos],
            by rw [hvσ, Nat.sub_add_cancel hpos]⟩) m
    have hcH : ∀ m, isFixedBySubgroup p H (Pol.coeff m) := fun m =>
      fixH_of (m := p) hc' (hcH' m) (hcσ m)
    have hyP : y = ∑ m ∈ Finset.range p, Pol.coeff m * wn ^ m := by
      have h0 := hPe 0 hp.out.pos
      have ht0' : t 0 = wn := by rw [htdef]; simp only; rw [pow_zero, one_smul]
      have hv0' : vv 0 = y := by rw [hvvdef]; simp only; rw [pow_zero, one_smul]
      rw [ht0', hv0'] at h0
      rw [← h0]
      apply Polynomial.eval_eq_sum_range'
      by_cases hP0 : Pol = 0
      · rw [hP0, Polynomial.natDegree_zero]; exact hp.out.pos
      · rw [Polynomial.natDegree_lt_iff_degree_lt hP0]; exact hPd
    choose xs hxsf hxs using fun m => hRH _ (hcH m)
    have hPc' : ∀ m, ‖Pol.coeff m‖ ≤ ‖y‖ * X ^ p := hPc
    set M := ‖y‖ * X ^ (2 * p) with hMdef
    have hM0 : 0 < M := by positivity
    have hXpm : ∀ m < p, X ^ m ≤ X ^ p := fun m hm => pow_le_pow_right₀ hX1.le hm.le
    have hXs : ∀ m ∈ Finset.range p, ‖TP.sharp (xs m * Wn ^ m) - Pol.coeff m * wn ^ m‖ ≤ B / p * M := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [map_mul, map_pow, ← hwndef, ← sub_mul, norm_mul, norm_pow]
      calc ‖TP.sharp (xs m) - Pol.coeff m‖ * ‖wn‖ ^ m ≤ (B / p * (‖y‖ * X ^ p)) * X ^ p := by
            refine mul_le_mul ((hxs m).trans (mul_le_mul_of_nonneg_left ?_ hη0))
              ((pow_le_pow_left₀ (norm_nonneg _) hwnX m).trans (hXpm m hm')) (by positivity)
              (by positivity)
            exact hPc' m
        _ = B / p * M := by rw [hMdef, two_mul, pow_add]; ring
    have hXsn : ∀ m ∈ Finset.range p, ‖xs m * Wn ^ m‖ ≤ M := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [← TP.sharp_norm, map_mul, map_pow, ← hwndef, norm_mul, norm_pow]
      have h1 : ‖TP.sharp (xs m)‖ ≤ ‖Pol.coeff m‖ := norm_le_of_norm_sub_le_mul_norm hη1.le (hxs m)
      calc ‖TP.sharp (xs m)‖ * ‖wn‖ ^ m ≤ (‖y‖ * X ^ p) * X ^ p :=
            mul_le_mul (h1.trans (hPc' m))
              ((pow_le_pow_left₀ (norm_nonneg _) hwnX m).trans (hXpm m hm')) (by positivity)
              (by positivity)
        _ = M := by rw [hMdef, two_mul, pow_add]; ring
    obtain ⟨z, -, hz1, hz2⟩ := exists_fixed_norm_between_invNormEpsSubOne_mul TP k hM0
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz1; exact absurd hz1 (not_le.2 hM0)
    refine ⟨∑ m ∈ Finset.range p, xs m * Wn ^ m, fun g hg => ?_, ?_⟩
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [smul_mul', smul_pow', hxsf m g (hH'H hg), hWnf g hg]
    · have hsum := sharp_sum_sc TP (Finset.range p) (fun m => xs m * Wn ^ m) z hz0
        (fun m hm => (hXsn m hm).trans hz1)
      have e : TP.sharp (∑ m ∈ Finset.range p, xs m * Wn ^ m) - y =
          (TP.sharp (∑ m ∈ Finset.range p, xs m * Wn ^ m) -
            ∑ m ∈ Finset.range p, TP.sharp (xs m * Wn ^ m)) +
          ∑ m ∈ Finset.range p, (TP.sharp (xs m * Wn ^ m) - Pol.coeff m * wn ^ m) := by
        rw [Finset.sum_sub_distrib, ← hyP]; ring
      have hfin : B / p * M ≤ (Real.sqrt p)⁻¹ * ‖y‖ := by
        have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0R
        have hBX : B * X ^ (2 * p) ≤ Real.sqrt p := by
          have h1 : B * X ^ (2 * p) ≤ X ^ (2 * p + 1) := by
            rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hkX (by positivity)
          refine h1.trans (Real.le_sqrt_of_sq_le ?_)
          rw [← pow_mul]
          have := hXN ((2 * p + 1) * 2) (by
            have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
            omega)
          exact (this.trans_le hpR).le
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0R.le
        rw [hMdef]
        calc B / p * (‖y‖ * X ^ (2 * p)) = (B * X ^ (2 * p)) / p * ‖y‖ := by ring
          _ ≤ Real.sqrt p / p * ‖y‖ := by gcongr
          _ = (Real.sqrt p)⁻¹ * ‖y‖ := by rw [Real.sqrt_div_self', one_div]
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine hsum.trans (le_trans ?_ hfin)
        calc ‖z‖ * (p : ℝ)⁻¹ ≤ (B * M) * (p : ℝ)⁻¹ := by gcongr
          _ = B / p * M := by ring
      · exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hXs).trans hfin
  exact ⟨⟨W, hWf, hmove⟩, hasSharpApproxModP_of_rel TP hRH'⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
