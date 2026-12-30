import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ZetaIntegralPoles

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace DiscreteSeriesParameters
open ZetaIntegralPoles Deligne.SeriesExpansions
variable {A : Space L n} {f : GLv v n → ℂ} {x : ℝ} {s : ℂ} {P Q : ℂ → ℂ}

variable (L) in
def Beyond (x : ℝ) (f : GLv v n → ℂ) : Prop := ∀ s : ℂ, -x < s.re → HasSum (fun k => Zeta.coeff L n f k * qs v s ^ k) (zeta L.μ L.ϖ n f s)
theorem beyond (h : Converges L.μ L.ϖ n (power n f (-x))) : Beyond L x f := fun s hs => by
  have := Zeta.summable h (s := s + x) (by simp; linarith)
  rw [show power n (power n f (-x)) (s + x) = power n f s from funext fun g => by rw [power, power, power, mul_assoc, ← exp_add]; congr 2; ring] at this
  unfold zeta
  convert this.of_norm.hasSum.tsum_fiberwise fun l => ∑ i, l i using 2 with k
  rw [Zeta.coeff, ← tsum_mul_right]
  exact tsum_congr fun l => by rw [cell_power L n f s, show ∑ i, l.1 i = k from l.2]
theorem Beyond.extend (h : Beyond L x f) (hx : 0 ≤ x) (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) (e : ∀ s : ℂ, 0 < s.re → Q s = P s * zeta L.μ L.ϖ n f s) (hs : -x < s.re) :
    Q s = P s * zeta L.μ L.ϖ n f s := by
  refine (hasSum (expands hQ) s).unique ?_
  rw [← times_eq hP hQ _ 1 fun s hs => ⟨_, h s (by linarith), (e s (by linarith)).symm⟩, expands hP s]
  simp only [Deligne.times, Finsupp.sum, Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  rw [← (Equiv.addRight i).hasSum_iff]
  convert (h s hs).mul_left (Deligne.coeff v P i * qs v s ^ i) using 2 with k
  simp [zpow_add₀ (residueCardCpow_ne (v := v) s)]; ring
theorem exists_mul_residueCardPow_eq_one {z : ℂ} (h : z ≠ 0) : ∃ s, z * qs v s = 1 ∧ (‖z‖ = 1 → s.re = 0) := by
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos one_lt_q).ne'
  refine ⟨log z / Real.log (q v), ?_, fun e => by rw [div_ofReal_re, log_re, e, Real.log_one, zero_div]⟩
  rw [EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_log h, ← exp_add, exp_log h, ← exp_zero]
  congr 1; field_simp; ring
theorem Beyond.laurent (h : Beyond L x f) (hx : 0 < x) {β : Multiset ℂ} (hβ : ∀ z ∈ β, ‖z‖ = 1) (hQ : Q ∈ laurent v) (e : ∀ s : ℂ, 0 < s.re → Q s = eulerFactorPolynomial β (qs v s) * zeta L.μ L.ϖ n f s) :
    (Function.support (Zeta.coeff L n f)).Finite := by
  have Λ := s_laurent K v
  induction β using Multiset.induction generalizing Q with
  | empty =>
    rw [unique (v := v) 1 fun s hs => ⟨_, h s (by linarith), by simpa [e s (by linarith), eulerFactorPolynomial] using hasSum (expands hQ) s⟩]
    exact Finsupp.hasFiniteSupport _
  | cons z β ih =>
    have z1 := hβ z (by simp)
    obtain ⟨s, a, b⟩ := exists_mul_residueCardPow_eq_one (v := v) (z := z) (by rintro rfl; simp at z1)
    obtain ⟨N, T, hT⟩ := (Λ.mem Q).1 hQ
    obtain ⟨T', rfl⟩ : Polynomial.X - Polynomial.C (qs v s) ∣ T := Polynomial.dvd_iff_isRoot.2 (by
      rw [Polynomial.IsRoot, ← hT, h.extend hx.le (Λ.euler _).1 hQ e (by linarith [b z1]), eul_cons, a]; simp)
    refine ih (Q := fun s' => -qs v s * T'.eval (qs v s') / qs v s' ^ N) (fun y hy => hβ y (by simp [hy])) ((Λ.mem _).2 ⟨N, -Polynomial.C (qs v s) * T', fun s' => ?_⟩) fun s' hs => ?_
    · rw [mul_div_cancel₀ _ (pow_ne_zero _ (residueCardCpow_ne _))]; simp
    · have := hT s'
      have ne := Zeta.eul_ne_zero (v := v) (β := {z}) (by simp [z1]) hs
      rw [e s' hs, eul_cons] at this
      rw [div_eq_iff (pow_ne_zero _ (residueCardCpow_ne _)), ← mul_right_inj' ne]
      simp only [eulerFactorPolynomial, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this ⊢
      linear_combination -this + qs v s' * T'.eval (qs v s') * a

theorem decay {π : Irr v (n + 1)} {Λ} (hΛ : π.Whittaker L Λ) (h : π.Pure L 0) (hx : 0 ≤ x) (h' : ∀ k c, 0 < k → k ≤ n → π.Exponent L k c → (n + 1) * x < order v c) (y : π.V) :
    ∃ C, ∀ l, ∀ κ ∈ KO v (n + 1), ‖π.coef Λ y (diagPow L.ϖ l * κ)‖ ≤ C * q v ^ (-x * ∑ i, (l i - l (Fin.last n) : ℝ) - twoRhoPairing l / 2) := by
  obtain ⟨e, he⟩ := π.exists_level y
  have cs : Continuous fun u : GLv v (n + 1) => sup 0 u := by simp only [sup_eq_trace]; exact (continuous_const.matrix_mul Units.continuous_val).matrix_trace
  obtain ⟨e', he'⟩ := Level.exists_grp_subset ((isOpen_lt cs.norm continuous_const).mem_nhds (x := 1) (show _ < ‖L.δ.val‖ by simp [sup_one]))
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (‖L.δ.val‖ / ‖e.1‖) (one_lt_q (v := v))
  have fx : Fixed π.ρ.dual (e'.grp _ ∩ {u | Uni u}) Λ := (fixed_dual (C := e'.sub _ ⊓ uniGrp)).2 fun u hu z => by
    rw [hΛ u z hu.2, L.self.eq_one (le_of_lt (he' hu.1)), one_mul]
  choose C hC using fun z => (s_decay L).bound n π _ Λ e' z h h' fx
  let μ : Fin (n + 1) → ℤ := fun i => -(D * i.val)
  obtain ⟨C', hC'⟩ := ((π.smooth.finite_orbit isCompact_integralGL₇ y).image fun z => C (π.ρ (diagPow L.ϖ (-μ)) z)).bddAbove
  refine ⟨|C'| * q v ^ (-x * ∑ i, (μ i - μ (Fin.last n) : ℝ) - twoRhoPairing μ / 2), fun l κ hκ => ?_⟩
  have q0 := q_pos (v := v)
  by_cases h0 : π.coef Λ y (diagPow L.ϖ l * κ) = 0
  · rw [h0, norm_zero]; positivity
  have an : Antitone (l + μ) := Fin.antitone_iff_succ_le.2 fun i => by
    have := (norm_le_of_ne_zero (L := L) (fun u g hu => by rw [Adm.coef, rep_mul, hΛ u _ hu]; rfl) e.2.1 e.2.2 (smoothOfLevel_iff.2 fun k hk g => by rw [Adm.coef, rep_mul, he k hk]; rfl) hκ h0
      (i := i.castSucc) (p := i.succ) rfl).trans (mul_le_mul_of_nonneg_right hD.le (norm_nonneg _))
    rw [Cell.norm_pow, Cell.norm_pow, ← zpow_natCast, ← zpow_add₀ q0.ne', zpow_le_zpow_iff_right₀ one_lt_q] at this
    simp [μ]; linarith
  have := hC (π.ρ (diagPow L.ϖ (-μ)) (π.ρ κ y)) _ an
  rw [← rep_mul, ← diagPow_add, add_neg_cancel_right, ← rep_mul] at this
  rw [mul_assoc, ← Real.rpow_add q0]
  refine this.trans (mul_le_mul ((hC' ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩).trans (le_abs_self _)) (Real.rpow_le_rpow_of_exponent_le one_lt_q.le ?_) (by positivity) (abs_nonneg _))
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => ((l + μ) i : ℝ)) ((l + μ) 0 : ℤ) fun i _ => by exact_mod_cast an i.zero_le
  simp only [twoRho_add₃, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left this hx]

theorem beyond_left {π : Irr v n} (hA : π.Fits A) (h : π.Pure L 0) (hx : 0 ≤ x) (h' : ∀ k c, 0 < k → k < n → π.Exponent L k c → n * x < order v c) {d} (hd : d ∈ A.pairData A) (h0 : d.Φ 0 = 0) :
    Beyond L x (d.left le_rfl) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero A.pos.ne'
  obtain ⟨Λ, b⟩ := hA
  obtain ⟨y, -, e⟩ := b.surjOn hd.1
  obtain ⟨C, hC⟩ := decay (Lim.whittaker b).2 h hx (fun k c a b c => by exact_mod_cast h' k _ a (by omega) c) y
  obtain ⟨D, hD⟩ := Series.lower L le_rfl A.pos d (A.whittaker _ hd.1).1 hd.2.2.2
  obtain ⟨M, hM⟩ := hd.2.2.1.continuous.bounded_above_of_compact_support hd.2.2.2
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (hd.2.2.1.eventually_eq 0)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ε⁻¹ (one_lt_q (v := v))
  have q0 := q_pos (v := v)
  refine beyond (Series.converges L (fun l o ho h => hD l o ho (left_ne_zero_of_mul h)) fun σ hσ => ?_)
  obtain ⟨C', hC'⟩ := (Space.tempered_data hd).2.1.2 σ hσ _ isCompact_integralGL₇
  refine ⟨|C| * |C'| * |M| * q v ^ (x * (n + 1) * N), fun l o ho => ?_⟩
  rw [Zeta.norm_power, left_self, norm_mul, norm_mul, norm_det_cell L ho, Real.log_zpow]
  rcases le_or_gt (l (Fin.last n)) N with le | lt
  · have a := (hC l o ho).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have a' := (hC' l o ho).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [e] at a
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul a a' (norm_nonneg _) (by positivity)) ((hM _).trans (le_abs_self _)) (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans ?_
    rw [mul_mul_mul_comm, mul_right_comm _ _ |M|, mul_assoc, mul_assoc _ (q v ^ _), ← mul_assoc _ _ (Real.log _), mul_comm _ (Real.log _), ← Real.rpow_def_of_pos q0, ← Real.rpow_add q0, ← Real.rpow_add q0,
      mul_assoc _ (q v ^ _), ← Real.rpow_add q0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_lt_q.le ?_) (by positivity)
    have : (l (Fin.last n) : ℝ) ≤ N := by exact_mod_cast le
    simp
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ x * (n + 1) by positivity)]
  · rw [hε, h0, norm_zero, mul_zero, zero_mul]
    · positivity
    rw [dist_zero_right, pi_norm_lt_iff ε0]
    intro j
    simp only [lastRow_succ, dg, Units.val_mul, diagonal_mul, norm_mul, Cell.norm_pow]
    refine (mul_le_of_le_one_right (by positivity) ((mem_integralGL_iff_norm_det_eq_one.1 ho).1 _ _)).trans_lt ?_
    rw [_root_.zpow_neg]
    exact inv_lt_of_inv_lt₀ ε0 (hN.trans (by exact_mod_cast zpow_lt_zpow_right₀ one_lt_q lt))
end DiscreteSeriesParameters

end GeneralLinearForms.LocalBijection
