import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.CoefficientDerivative
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.FunctionalPullback

open Polynomial Finset Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd.I
open K
variable {p : ℕ} [hp : Fact p.Prime] {Q : (O p)[X]} {ρ : FunctionalSequence p} {ϖ : O p} {M : ℝ}
theorem nat_le {m : ℕ} (h : m ≠ 0) (x : ℂ_[p]) : ‖x‖ ≤ m * ‖m * x‖ := by
  obtain ⟨w, e⟩ := map_dvd (ι (p := p)) (KE.kedlaya_natCast_dvd_padicInt_pow (p := p) (Nat.log p m) m (by omega) (Nat.lt_pow_succ_log_self hp.out.one_lt m))
  have e' := congrArg (fun t : O p => ‖(t : ℂ_[p]) * x‖) e
  simp only [map_pow, map_natCast] at e'
  push_cast at e'
  rw [norm_mul, norm_pow, norm_p, inv_pow, mul_right_comm, norm_mul] at e'
  have q := p_pos (p := p)
  have l : ((p : ℝ)) ^ Nat.log p m ≤ m := by exact_mod_cast Nat.pow_log_le_self p h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  rw [← inv_mul_le_iff₀ (by positivity), e']
  exact mul_le_of_le_one_right (norm_nonneg _) (O.le _)
theorem lim2 (l : ‖(ϖ : ℂ_[p])‖ < 1) (c : ℕ) (M0 : 0 ≤ M) {x : ℕ → ℂ_[p]}
    (h : ∀ N ≠ 0, ‖x N‖ ≤ M * ((c * (N + 1) ^ 2 : ℕ) + 4) ^ 4 * ‖(ϖ : ℂ_[p])‖ ^ N) : Tendsto x atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 ((abs_norm _).trans_lt l)).const_mul (M * (4 * c + 4) ^ 4)
  rw [mul_zero] at t
  refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun N a => (h N (by omega)).trans ?_) t
  have a' : (1 : ℝ) ≤ N := by exact_mod_cast a
  have b : ((c * (N + 1) ^ 2 : ℕ) : ℝ) + 4 ≤ (4 * c + 4) * N ^ 2 := by
    have : ((N : ℝ) + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    push_cast; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) c)]
  calc _ ≤ M * ((4 * c + 4) * N ^ 2) ^ 4 * ‖(ϖ : ℂ_[p])‖ ^ N := by gcongr
    _ = _ := by ring
def gq {T : Type} [CommRing T] (y u : T) : T := u * (u - 1) * (u - y)
abbrev LiftInvSqrtNumerator (m N : ℕ) (Q : (O p)[X]) (y : O p) (u : (O p)[X]) := TruncatedInvSqrtNumerator (C.comp ι) (hf p) m N Q (gq (C y) u - Q ^ (2 * m + 1))
theorem sub_dvd_legendreCubic_sub {T : Type} [CommRing T] (y u v : T) : u - v ∣ gq y u - gq y v :=
  ⟨u ^ 2 + u * v + v ^ 2 - (1 + y) * (u + v) + y, by unfold gq; ring⟩
theorem alg {T B : Type} [CommRing T] [CommRing B] [BinomialRing B] {ψ : B →+* T} {h : B} (hh : 2 * h = 1) {m N e D i : ℕ} {Q u₀ r : T[X]} {y ϖ : T} (mo : Q.Monic)
    (dg : Q.natDegree ≤ 3) (s1 : C ϖ ∣ r) (s2 : C ϖ ∣ gq (C y) u₀ - Q ^ (2 * m + 1)) (h0 : u₀.natDegree ≤ e) (h1 : r.natDegree ≤ e)
    (h2 : 2 * m + 1 ≤ e) (hi : i ≤ 1) (hD : (N + 1) * (3 * (1 + e)) ≤ D) : ∃ ω S : T[X][X], BidegreeLE D ω ∧ BidegreeLE D S ∧
    ω.eval 1 = derivative (u₀ + r) * (u₀ + r) ^ i * TruncatedInvSqrtNumerator (C.comp ψ) h m N Q (gq (C y) (u₀ + r) - Q ^ (2 * m + 1)) ∧
    ω.eval 0 = derivative u₀ * u₀ ^ i * TruncatedInvSqrtNumerator (C.comp ψ) h m N Q (gq (C y) u₀ - Q ^ (2 * m + 1)) ∧
    C (C ϖ ^ N) ∣ C Q * (2 * derivative ω) - (C Q * (2 * d₂ _ S) - (2 * ((2 * m + 1) * N + m) + 1 : ℕ) * (S * C (derivative Q))) := by
  have dl : ∀ x w : T[X], x.natDegree ≤ e → w.natDegree ≤ e → BidegreeLE (1 + e) (C x + X * C w) := fun x w a a' =>
    (bidegree_C (a.trans (by omega))).add (bidegree_X.mul (bidegree_C a'))
  have dd : ∀ x : T[X], x.natDegree ≤ e → (derivative x).natDegree ≤ e := fun x a => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans a)
  have du := dl _ _ h0 h1
  have du' := dl _ _ (dd _ h0) (dd _ h1)
  have e1 : d₁ _ (C u₀ + X * C r) = C r := by simp [d₁_eq]
  have e2 : d₂ _ (C u₀ + X * C r) = C (derivative u₀) + X * C (derivative r) := by
    rw [map_add, Derivation.leibniz, d₂_C, d₂_C, d₂_X, smul_zero, add_zero, smul_eq_mul]
  have e3 : d₁ _ (C (derivative u₀) + X * C (derivative r)) = d₂ _ (C r) := by simp [d₁_eq, d₂_C]
  have s3 : C (C ϖ) ∣ gq (C (C y)) (C u₀ + X * C r) - C Q ^ (2 * m + 1) := by
    have := ((((_root_.map_dvd C s1).mul_left X).trans (add_sub_cancel_left (C u₀) _).symm.dvd).trans (sub_dvd_legendreCubic_sub (C (C y)) _ (C u₀))).add (_root_.map_dvd C s2)
    simpa only [gq, map_sub, map_mul, map_pow, map_one, sub_add_sub_cancel] using this
  have v : ∀ x, eval x ((C (derivative u₀) + X * C (derivative r)) * (C u₀ + X * C r) ^ i *
      TruncatedInvSqrtNumerator ((C.comp C).comp ψ) h m N (C Q) (gq (C (C y)) (C u₀ + X * C r) - C Q ^ (2 * m + 1))) =
      (derivative u₀ + x * derivative r) * (u₀ + x * r) ^ i * TruncatedInvSqrtNumerator (C.comp ψ) h m N Q (gq (C y) (u₀ + x * r) - Q ^ (2 * m + 1)) := fun x => by
    simp only [TruncatedInvSqrtNumerator, gq, eval_finset_sum, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one, RingHom.comp_apply]
  have v1 := v 1
  have v0 := v 0
  simp only [one_mul, zero_mul, add_zero, ← derivative_add] at v1 v0
  generalize (C u₀ + X * C r : T[X][X]) = u at *
  generalize (C (derivative u₀) + X * C (derivative r) : T[X][X]) = u' at *
  have g : Reg (C (C ϖ) ^ N) (C Q) := by simpa only [map_pow] using (reg_monic mo (ϖ ^ N)).C
  have dq : BidegreeLE (3 * (1 + e)) (C Q ^ (2 * m + 1)) := ((bidegree_C dg).pow _).mono (by omega)
  have dV := (((du.mul (du.sub bidegree_one)).mul (du.sub (bidegree_C (x := C y) (by simp)))).mono (n' := 3 * (1 + e)) (by omega) |>.sub dq).Vn
    (ψ := ψ) (h := h) (N := N) dq
  have dt : BidegreeLE (1 + e) (u ^ i) := (du.pow i).mono ((Nat.mul_le_mul_right _ hi).trans_eq (one_mul _))
  have dω := ((du'.mul dt).mul dV).mono (n' := D) (by rw [add_one_mul] at hD; omega)
  have dS := ((dt.mul (bidegree_C h1)).mul dV).mono (n' := D) (by rw [add_one_mul] at hD; omega)
  have H := hom (d₁ _) (d₂ _) (G' := 3 * u ^ 2 - 2 * (1 + C (C y)) * u + C (C y)) (t := u ^ i) g (by rw [← map_pow, d₁_eq, derivative_C])
    (by rw [← map_pow, ← map_pow, d₂_C, derivative_C, map_zero]) (by rw [d₁_eq, derivative_C])
    (by simp only [gq, Derivation.leibniz, map_sub, e1, Derivation.map_one_eq_zero, d₁_eq (C _), derivative_C, smul_eq_mul]; ring)
    (by simp only [gq, Derivation.leibniz, map_sub, e2, Derivation.map_one_eq_zero, d₂_C, derivative_C, map_zero, smul_eq_mul]; ring) e3
    (by simp only [Derivation.leibniz_pow, e1, e2, smul_eq_mul, nsmul_eq_mul]; ring)
    (pow_dvd_truncatedInvSqrt_sq_mul_sub (ψ := (C.comp C).comp ψ) hh g s3)
  rw [← map_pow, d₁_eq, d₂_C] at H
  exact ⟨_, _, dω, dS, v1, v0, H⟩
theorem num {m e : ℕ} (N : ℕ) (h : 2 * m + 1 ≤ e) : e + 2 * (N * e) ≤ 2 * e * (N + 1) ∧ (N + 1) * (3 * (1 + 2 * e * (N + 1))) ≤ 12 * e * (N + 1) ^ 2 ∧
    ((2 * m + 1) * N + m) * 3 + 3 + 2 * e * (N + 1) ≤ 12 * e * (N + 1) ^ 2 := by
  have a := Nat.mul_le_mul_left e (Nat.le_self_pow two_ne_zero (N + 1))
  have b := Nat.mul_le_mul_right (N + 1) h
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

section
variable (f : IsFn Q ρ) (M0 : 0 ≤ M) (b : ∀ n R (D : ℕ), n ≤ D → R.natDegree ≤ D → ‖ρ n R‖ ≤ M * (D + 1) ^ 2) (c : Cub Q)
include f M0 b
theorem small4 {n N D : ℕ} {R} (d : C ϖ ^ N ∣ R) (hn : n ≤ D) (hR : R.natDegree ≤ D) : ‖ρ n R‖ ≤ M * (D + 4) ^ 4 * ‖(ϖ : ℂ_[p])‖ ^ N := by
  refine (f.small b d hn hR).trans ?_
  have : ((D : ℝ) + 1) ^ 2 ≤ (D + 4) ^ 4 := (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) D]) (by norm_num))
  gcongr
include c
theorem integ {n N D : ℕ} {ω S : (O p)[X][X]} (hω : BidegreeLE D ω) (hS : BidegreeLE D S) (hn : n ≤ D)
    (d : C (C ϖ ^ N) ∣ C Q * (2 * derivative ω) - (C Q * (2 * d₂ _ S) - (2 * n + 1 : ℕ) * (S * C (derivative Q)))) :
    ‖ρ n (ω.eval 1) - ρ n (ω.eval 0)‖ ≤ 2 * M * (D + 4) ^ 4 * ‖(ϖ : ℂ_[p])‖ ^ N := by
  have k : ∀ k < D, ‖ρ n (ω.coeff (k + 1))‖ ≤ 2 * D * (M * (D + 4) ^ 2 * ‖(ϖ : ℂ_[p])‖ ^ N) := fun k hk => by
    have e := (C_dvd_iff_dvd_coeff _ _).1 d k
    simp only [coeff_sub, coeff_C_mul, coeff_natCast_mul, coeff_ofNat_mul, coeff_mul_C, d₂_coeff, coeff_derivative] at e
    rw [show 2 * (ω.coeff (k + 1) * (k + 1)) = (2 * (k + 1) : ℕ) * ω.coeff (k + 1) by push_cast; ring,
      show 2 * derivative (S.coeff k) = (2 : ℕ) * derivative (S.coeff k) by push_cast; ring] at e
    have z : ∀ (i : ℕ) (x : (O p)[X]), (i * x).natDegree ≤ x.natDegree := fun i x => by rw [← map_natCast C]; exact natDegree_C_mul_le _ _
    have s := f.small b (n := n + 1) (D := 3 + D) e (by omega) ((natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le c.deg.le ((z _ _).trans (hω.2 _))) ((natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le c.deg.le ((z _ _).trans ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hS.2 _)))))
      ((z _ _).trans ((natDegree_mul_le_of_le (hS.2 _) ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans c.deg.le))).trans_eq (add_comm _ _)))))))
    have x := f.ex n (S.coeff k)
    rw [f.sub, f.sub, f.up, f.up, f.nat, f.nat, f.nat, show ((2 : ℕ) : ℂ_[p]) * ρ n (derivative (S.coeff k)) - _ = 0 by
      push_cast; linear_combination x, sub_zero] at s
    refine (nat_le (m := 2 * (k + 1)) (by omega) _).trans (mul_le_mul (by exact_mod_cast (by omega)) (s.trans_eq ?_) (norm_nonneg _) (by positivity))
    push_cast; ring
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hω.1), ← coeff_zero_eq_eval_zero, f.sum, sum_range_succ']
  simp only [one_pow, mul_one, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ fun i hi => k i (mem_range.1 hi)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ (D + 4) * (2 * (D + 4) * (M * (D + 4) ^ 2 * ‖(ϖ : ℂ_[p])‖ ^ N)) := by gcongr <;> linarith
    _ = _ := by ring
theorem step {m N e D i : ℕ} {u₀ r : (O p)[X]} {y : O p} (s1 : C ϖ ∣ r) (s2 : C ϖ ∣ gq (C y) u₀ - Q ^ (2 * m + 1)) (h0 : u₀.natDegree ≤ e) (h1 : r.natDegree ≤ e)
    (h2 : 2 * m + 1 ≤ e) (hi : i ≤ 1) (hD : (N + 1) * (3 * (1 + e)) ≤ D) :
    (derivative (u₀ + r) * (u₀ + r) ^ i * LiftInvSqrtNumerator m N Q y (u₀ + r)).natDegree ≤ D ∧
    ‖ρ ((2 * m + 1) * N + m) (derivative (u₀ + r) * (u₀ + r) ^ i * LiftInvSqrtNumerator m N Q y (u₀ + r)) - ρ ((2 * m + 1) * N + m) (derivative u₀ * u₀ ^ i * LiftInvSqrtNumerator m N Q y u₀)‖ ≤
      2 * M * (D + 4) ^ 4 * ‖(ϖ : ℂ_[p])‖ ^ N := by
  obtain ⟨ω, S, dω, dS, v1, v0, H⟩ := alg (ψ := ι) (hf_eq c.two) c.mon c.deg.le s1 s2 h0 h1 h2 hi hD
  rw [← v1, ← v0]
  exact ⟨dω.ev, integ f M0 b c dω dS (le_trans (by nlinarith only [h2]) hD) H⟩
end

theorem part (f : IsFn Q ρ) (b : Bd ρ) {m : ℕ} {E : (O p)[X]} (s : K.HasSmallCoefficients E) (R) :
    Tendsto (fun N => ρ ((2 * m + 1) * N + m) (R * TruncatedInvSqrtNumerator (C.comp ι) (hf p) m N Q E)) atTop (𝓝 (sh E (pw m ρ) 0 R)) := by
  refine ((f.pw m).summable_padic_series_terms (b.pw m) s (bo 0) 0 R).hasSum.tendsto_sum_nat.congr fun N => ?_
  rw [TruncatedInvSqrtNumerator, mul_sum, f.sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hk).le
  rw [Nat.add_sub_cancel_left, pw, ← f.smul, ← f.functional_add_pow_mul _ ((2 * m + 1) * j)]
  congr 1
  · ring
  · rw [bo, RingHom.comp_apply]; ring

theorem main (f : IsFn Q ρ) (c : Cub Q) (l : ‖(ϖ : ℂ_[p])‖ < 1) {m : ℕ} {u₀ a b w L : (O p)[X]} {y μ : O p} (s1 : C ϖ ∣ a - u₀) (s2 : C ϖ ∣ b - 1) (s3 : C ϖ ∣ w - Q ^ m)
    (curveCondition : a * (a - b ^ 2) * (a - C y * b ^ 2) = Q * w ^ 2) (der : derivative a * b - 2 * a * derivative b = C μ * w)
    (snd : C μ ^ 2 * a = L * b ^ 2 - 4 * Q * (derivative (derivative b) * b - derivative b ^ 2) - 2 * derivative Q * derivative b * b) :
    sh (gq (C y) u₀ - Q ^ (2 * m + 1)) (pw m ρ) 0 (derivative u₀ * u₀ ^ 0) = μ * ρ 0 1 ∧
      μ * sh (gq (C y) u₀ - Q ^ (2 * m + 1)) (pw m ρ) 0 (derivative u₀ * u₀ ^ 1) = ρ 0 L := by
  have s4 : C ϖ ∣ gq (C y) u₀ - Q ^ (2 * m + 1) := by
    have := (((s1.trans (sub_dvd_legendreCubic_sub (C y) a u₀)).neg_right.add (s2.mul_right ((b + 1) * a * ((1 + C y) * a - C y * (b ^ 2 + 1))))).add (s3.mul_right (Q * (w + Q ^ m))))
    convert this using 1
    unfold gq; linear_combination curveCondition
  obtain ⟨M, M0, bd⟩ := f.bd c
  obtain ⟨e, ea, eb, eu, eL, em⟩ : ∃ e, a.natDegree ≤ e ∧ (1 - b).natDegree ≤ e ∧ u₀.natDegree ≤ e ∧ L.natDegree ≤ e ∧ 2 * m + 1 ≤ e :=
    ⟨a.natDegree + (1 - b).natDegree + u₀.natDegree + L.natDegree + (2 * m + 1), by omega⟩
  have eb' : (derivative b).natDegree ≤ e := by
    simpa using (natDegree_derivative_le (1 - b)).trans ((Nat.sub_le _ _).trans eb)
  obtain ⟨β, b1, b2⟩ : ∃ β : ℕ → (O p)[X], (∀ N, C ϖ ^ N ∣ b * β N - 1) ∧ ∀ N, (β N).natDegree ≤ N * e := ⟨fun N => ∑ i ∈ range N, (1 - b) ^ i, fun N => by
    have := mul_neg_geom_sum (1 - b) N
    rw [sub_sub_cancel] at this
    rw [this, sub_sub_cancel_left, dvd_neg]
    exact pow_dvd_pow_of_dvd (dvd_sub_comm.1 s2) N, fun N => natDegree_sum_le_of_forall_le _ _ fun i hi =>
      natDegree_pow_le.trans (Nat.mul_le_mul (mem_range.1 hi).le eb)⟩
  have g := fun N => show Reg (C ϖ ^ N) Q by simpa only [map_pow] using reg_monic c.mon (ϖ ^ N)
  have z := fun N => show d₁ _ (C ϖ ^ N) = 0 by rw [← map_pow, d₁_eq, derivative_C]
  have du : ∀ N, (a * β N ^ 2).natDegree ≤ 2 * e * (N + 1) := fun N =>
    (natDegree_mul_le_of_le ea (natDegree_pow_le_of_le 2 (b2 N))).trans (by have := num N em; omega)
  have key : ∀ i ≤ 1, Tendsto (fun N => μ * ρ 0 ((a * β N ^ 2) ^ i)) atTop (𝓝 (sh (gq (C y) u₀ - Q ^ (2 * m + 1)) (pw m ρ) 0 (derivative u₀ * u₀ ^ i))) := fun i hi => by
    have st := fun N (n0 : N ≠ 0) => show _ ∧ _ ∧ _ from
      have t1 : C ϖ ∣ β N - 1 := by
        convert ((dvd_pow_self _ n0).trans (b1 N)).sub (s2.mul_right (β N)) using 1; ring
      have t2 : C ϖ ∣ a * β N ^ 2 - u₀ := by convert s1.add (t1.mul_right (a * (β N + 1))) using 1; ring
      ⟨end1 (ψ := C.comp ι) (d₁ _) (g N) (z N) (b1 N) (hf_eq c.two) t1 s3 (G := gq (C y) (a * β N ^ 2)) rfl
        (by simpa using (t2.trans (sub_dvd_legendreCubic_sub (C y) _ u₀)).add s4) curveCondition der,
      step f M0 bd c (N := N) (e := 2 * e * (N + 1)) (D := 12 * e * (N + 1) ^ 2) t2 s4 (by have := num N em; omega)
        ((natDegree_sub_le _ _).trans (max_le (du N) (by have := num N em; omega))) (by have := num N em; omega) hi (num N em).2.1⟩
    simp only [add_sub_cancel, d₁_eq] at st
    have A := lim2 l (12 * e) (by positivity) fun N n0 => (st N n0).2.2
    have B := lim2 l (12 * e) M0 fun N n0 => small4 f M0 bd (n := (2 * m + 1) * N + m)
      (R := derivative (a * β N ^ 2) * (a * β N ^ 2) ^ i * LiftInvSqrtNumerator m N Q y (a * β N ^ 2) - C μ * (Q ^ ((2 * m + 1) * N + m) * (a * β N ^ 2) ^ i))
      (by convert (st N n0).1.mul_right ((a * β N ^ 2) ^ i) using 1; ring) (by have := num N em; omega)
      ((natDegree_sub_le _ _).trans (max_le (st N n0).2.1 ((natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (natDegree_pow_le_of_le _ c.deg.le)
        (natDegree_pow_le_of_le i (du N))).trans (by have := Nat.mul_le_mul_right (2 * e * (N + 1)) hi; have := num N em; omega)))))
    have := ((part f (f.bd c) (m := m) ⟨ϖ, l, s4⟩ (derivative u₀ * u₀ ^ i)).add A).sub B
    rw [add_zero, sub_zero] at this
    refine this.congr fun N => ?_
    have := f.functional_add_pow_mul 0 ((2 * m + 1) * N + m) ((a * β N ^ 2) ^ i)
    rw [zero_add] at this
    rw [f.sub, f.smul, this]; ring
  refine ⟨tendsto_nhds_unique (key 0 zero_le_one) (by simp), tendsto_nhds_unique ((key 1 le_rfl).const_mul _) ?_⟩
  have dβ := fun N => natDegree_mul_le_of_le eb' (b2 N)
  have B := lim2 l (12 * e) M0 fun N n0 => small4 f M0 bd (n := 0)
    (R := C (μ ^ 2) * (a * β N ^ 2) - (L - (C 4 * (derivative (derivative b * β N) * Q) + C 2 * (derivative b * β N * derivative Q))))
    (by simpa only [map_pow, map_ofNat, d₁_eq] using end2 (d₁ _) (g N) (z N) (b1 N) snd) (Nat.zero_le _)
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ((du N).trans (by have := num N em; omega))) ((natDegree_sub_le _ _).trans (max_le (eL.trans (by have := num N em; omega))
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (dβ N))) c.deg.le).trans (by have := num N em; omega)))
        ((natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (dβ N) ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans c.deg.le))).trans (by have := num N em; omega))))))))
  have := B.add_const (ρ 0 L)
  rw [zero_add] at this
  refine this.congr fun N => ?_
  have x := f.ex' 0 (derivative b * β N)
  rw [f.sub, f.sub, f.add, f.smul, f.smul, f.smul, pow_one]
  have n4 : ((4 : O p) : ℂ_[p]) = 4 := rfl
  have n2 : ((2 : O p) : ℂ_[p]) = 2 := rfl
  rw [n4, n2]; push_cast at x ⊢
  linear_combination 2 * x

end MumfordTateTateForms.LG.Sd.I
