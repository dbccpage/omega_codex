import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_cls
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SelbergMembership

lemma gl (s : ℂ) (hs : 0 < s.re) (l : List ℂ) (hl : ∀ x ∈ l, 0 ≤ x.re) :
    (((Real.pi : ℂ) ^ (-s / 2)) ^ l.length * ((l.map fun x => ((1 / 2 : ℝ), x / 2)).map fun x : ℝ × ℂ => Gamma (x.1 * s + x.2)).prod) * (l.map fun x => (Real.pi : ℂ) ^ (-x / 2)).prod * ig l s = 1 := by
  induction l with
  | nil => simp [ig]
  | cons a l ih =>
    have h1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h2 : Gammaℝ (s + a) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by have := hl a (by simp); rw [add_re]; linarith)
    have h3 : Gammaℝ (s + a) = (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-a / 2) * Gamma (((1 / 2 : ℝ) : ℂ) * s + a / 2) := by
      rw [Gammaℝ_def, ← cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
      congr 2
      · ring
      · push_cast; ring
    have h4 : ig (a :: l : List ℂ) s = (Gammaℝ (s + a))⁻¹ * ig l s := by
      rw [← Multiset.cons_coe, ig, Multiset.map_cons, Multiset.prod_cons]; rfl
    have h5 := mul_inv_cancel₀ h2
    nth_rewrite 1 [h3] at h5
    rw [h4, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, pow_succ]
    linear_combination (exp := 1) h1 * ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-a / 2) * Gamma (((1 / 2 : ℝ) : ℂ) * s + a / 2) * (Gammaℝ (s + a))⁻¹) + h5

lemma kp (N : ℝ) (hN : 0 < N) (d : ℕ) (s : ℂ) : ((Real.exp (Real.log N / 2 - d * Real.log Real.pi / 2) : ℝ) : ℂ) ^ s = (N : ℂ) ^ (s / 2) * ((Real.pi : ℂ) ^ (-s / 2)) ^ d := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero _)), cpow_def_of_ne_zero (ofReal_ne_zero.2 hN.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ← ofReal_log hN.le, ← ofReal_log Real.pi_pos.le, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma gam (N : ℝ) (hN : 0 < N) (μ : Multiset ℂ) (hμ : ∀ x ∈ μ, 0 ≤ x.re) : ∃ (γ : GammaFactors.GammaFactorData) (c : ℂ), γ.Ok μ.card ∧ ∀ s : ℂ, 0 < s.re → γ.val s * c * ig μ s = (N : ℂ) ^ (s / 2) := by
  induction μ using Quotient.inductionOn with
  | h l =>
    refine ⟨⟨Real.exp (Real.log N / 2 - l.length * Real.log Real.pi / 2), l.map fun x => ((1 / 2 : ℝ), x / 2)⟩, (l.map fun x => (Real.pi : ℂ) ^ (-x / 2)).prod, ⟨Real.exp_pos _, fun x hx => ?_, ?_⟩, fun s hs => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hμ y (by simpa using hy)
      refine ⟨by norm_num, ?_⟩
      simp only [div_ofNat_re]; linarith
    · simp [Function.comp_def]
      ring
    · have := gl s hs l fun x hx => hμ x (by simpa using hx)
      simp only [GammaFactors.GammaFactorData.val, Multiset.quot_mk_to_coe]
      rw [kp N hN]
      linear_combination (N : ℂ) ^ (s / 2) * this

theorem fe (d m : ℕ) (F G : ℂ → ℂ) (hG : ∀ s ≠ 1, G s = (s - 1) ^ m * F s) (h : ClearedFunctionalEquation d m G) (h0 : ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ G s ≠ 0) :
    ∃ (γ : GammaFactors.GammaFactorData) (ε : ℂ), γ.Ok d ∧ ‖ε‖ = 1 ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 → γ.val s * F s = ε * conj (γ.val (1 - conj s) * F (1 - conj s)) := by
  obtain ⟨N, μ, ε, hN, rfl, hμ, -, h⟩ := h
  obtain ⟨γ, c, ok, hγ⟩ := gam N hN μ hμ
  have hN' : ∀ w : ℂ, (N : ℂ) ^ w ≠ 0 := fun w => by simp [hN.ne']
  have nz : ∀ s : ℂ, 0 < s.re → γ.val s ≠ 0 ∧ c ≠ 0 ∧ ig μ s ≠ 0 := fun s hs => by
    have := hN' (s / 2)
    rw [← hγ s hs, mul_ne_zero_iff, mul_ne_zero_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hr : ∀ s : ℂ, (1 - conj s).re = 1 - s.re := fun s => by simp
  have key : ∀ s : ℂ, 0 < s.re → s.re < 1 → γ.val s * F s = (ε * conj c / c) * conj (γ.val (1 - conj s) * F (1 - conj s)) := by
    intro s h1 h2
    have h3 : 0 < (1 - conj s).re := by rw [hr]; linarith
    have s1 : s ≠ 1 := by rintro rfl; simp at h2
    have s0 : s ≠ 0 := by rintro rfl; simp at h1
    have s2 : 1 - conj s ≠ 1 := by simpa using s0
    have e := h s
    have e1 := hγ s h1
    have e2 := congrArg conj (hγ _ h3)
    have e3 : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = (N : ℂ) ^ ((1 - s) / 2) := by
      have := cpow_conj (N : ℂ) ((1 - conj s) / 2) (by rw [arg_ofReal_of_nonneg hN.le]; exact Real.pi_pos.ne)
      rw [conj_ofReal] at this
      rw [← this]; simp [map_ofNat]
    rw [e3, map_mul, map_mul] at e2
    rw [hG s s1, hG _ s2, ← e1, ← e2, map_mul, map_pow, map_sub, map_sub, map_one, conj_conj, sub_sub_cancel_left] at e
    obtain ⟨-, c0, i1⟩ := nz s h1
    have i2 : conj (ig μ (1 - conj s)) ≠ 0 := (map_ne_zero _).2 (nz _ h3).2.2
    have p1 : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 s1)
    have p2 : (-s) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 s0)
    rw [map_mul, div_mul_eq_mul_div, eq_div_iff c0]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero i1 i2) (mul_ne_zero p1 p2))
    linear_combination e
  refine ⟨γ, ε * conj c / c, ok, ?_, key⟩
  obtain ⟨s, h1, h2, h3⟩ := h0
  have s1 : s ≠ 1 := by rintro rfl; simp at h2
  have f0 : γ.val s * F s ≠ 0 := mul_ne_zero (nz s h1).1 (by rw [hG s s1] at h3; exact right_ne_zero_of_mul h3)
  have a1 := congrArg norm (key s h1 h2)
  have a2 := congrArg norm (key (1 - conj s) (by rw [hr]; linarith) (by rw [hr]; linarith))
  rw [show 1 - conj (1 - conj s) = s by simp] at a2
  rw [norm_mul (ε * conj c / c), norm_conj] at a1 a2
  rw [a2, ← mul_assoc] at a1
  have a3 : ‖ε * conj c / c‖ ^ 2 = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.2 f0)
    rw [one_mul, sq]; exact a1.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 a3

end GeneralLinearForms.Proofs₂.SelbergMembership_cls
