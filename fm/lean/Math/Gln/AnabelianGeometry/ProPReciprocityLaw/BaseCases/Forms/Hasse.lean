import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Values
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Hecke

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open ModularForm (E₄ E₆ discriminant)
open EisensteinSeries (E2)
open Derivative Filter

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

namespace Forms

variable {R : Subring ℂ} {k : ℤ} {f g A : ℍ → ℂ}

theorem apply_I_eq_zero (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (hk : k % 4 = 2) :
    f UpperHalfPlane.I = 0 := by
  have h := (ModularForm.slash_action_eq'_iff _ _ _ _).mp (congrFun (hf ModularGroup.S) UpperHalfPlane.I)
  have hS : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [modular_S_smul]
    ext
    simp
  have hI : Complex.I ^ k = -1 := by rw [Complex.I_zpow_eq_zpow_mod, hk, zpow_ofNat, Complex.I_sq]
  rw [hS] at h
  simpa [ModularGroup.coe_S, hI, CharZero.eq_neg_self_iff] using h

theorem E₆_apply_I : E₆ UpperHalfPlane.I = 0 := apply_I_eq_zero (modularForm_slash E₆) rfl

theorem iterate_deriv_sub (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (n : ℕ) :
    D^[n] (f - g) = D^[n] f - D^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, normalizedDerivOfComplex_sub _ _ hf hg]
    exact ih (normalizedDerivOfComplex_mdifferentiable hf) (normalizedDerivOfComplex_mdifferentiable hg)

theorem iterate_deriv_smul (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (c : ℂ) (n : ℕ) :
    D^[n] (c • f) = c • D^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, normalizedDerivOfComplex_smul _ _ hf]
    exact ih (normalizedDerivOfComplex_mdifferentiable hf)

theorem iterate_deriv_pow_mul (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    {τ : ℍ} (h0 : f τ = 0) (n : ℕ) : D^[n] (f ^ n * g) τ = n.factorial * D f τ ^ n * g τ := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have e : D (f ^ (n + 1) * g) = f ^ n * ((n + 1 : ℂ) • (D f * g) + f * D g) := by
      rw [normalizedDerivOfComplex_mul _ _ (hf.pow _) hg, normalizedDerivOfComplex_pow _ _ hf]
      ext z
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul]
      push_cast
      ring
    rw [Function.iterate_succ_apply, e,
      ih ((((normalizedDerivOfComplex_mdifferentiable hf).mul hg).const_smul _).add
        (hf.mul (normalizedDerivOfComplex_mdifferentiable hg)))]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h0, Nat.factorial_succ]
    push_cast
    ring

theorem isobaric_of_neg (hk : k < 0) : isobaric R k = ⊥ :=
  Submodule.span_eq_bot.mpr fun _ ⟨a, b, h, _⟩ => by omega

theorem exists_eq_add_E₆_mul (hf : f ∈ isobaric R k) :
    ∃ (c : R), ∃ g ∈ isobaric R (k - 6), f = c • ⇑E₄ ^ (k / 4).toNat + ⇑E₆ * g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, _ | b, h, rfl⟩ := hf
    · exact ⟨1, 0, zero_mem _, by simp [show (k / 4).toNat = a by omega]⟩
    · exact ⟨0, _, monomial_mem_isobaric a b (by omega), by rw [zero_smul]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add f f' _ _ hf hf' =>
    obtain ⟨c, g, hg, rfl⟩ := hf
    obtain ⟨c', g', hg', rfl⟩ := hf'
    exact ⟨c + c', _, add_mem hg hg', by rw [add_smul]; ring⟩
  | smul r f _ hf =>
    obtain ⟨c, g, hg, rfl⟩ := hf
    exact ⟨r * c, _, Submodule.smul_mem _ r hg, by rw [smul_add, mul_smul, mul_smul_comm]⟩

theorem serreDerivative_serreDerivative (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (k : ℂ) :
    serreDerivative (k + 2) (serreDerivative k f) + (12 : ℂ)⁻¹ ^ 2 • (⇑E₄ * f) =
      D (D f) + (k + 1) • (12 : ℂ)⁻¹ ^ 2 • (k • (E2 * E2 * f) + ⇑E₄ * f - (24 : ℂ) • (E2 * D f)) := by
  have e : serreDerivative k f = D f - (k * 12⁻¹) • E2 * f := rfl
  have h2 := E2_mdifferentiable.const_smul (k * 12⁻¹)
  ext τ
  rw [Pi.add_apply, serreDerivative_apply, e,
    normalizedDerivOfComplex_sub _ _ (normalizedDerivOfComplex_mdifferentiable hf) (h2.mul hf),
    normalizedDerivOfComplex_mul _ _ h2 hf, normalizedDerivOfComplex_smul _ _ E2_mdifferentiable,
    normalizedDerivOfComplex_E₂]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_deriv_deriv_eq_smul (hR : IsCoefficientRing R) {q : ℂ} (hq : q ≠ 0) (hk : k + 1 = q)
    (hA : IsFormOver R k A) (hinv : ∀ γ : SL(2, ℤ), A ∣[k] γ = A)
    (h1 : HasFourierSeriesOver R (q⁻¹ • (A - 1))) : ∃ g, IsQuasimodular R g ∧ D (D A) = q • g := by
  have hd := hA.mdifferentiable
  have e := serreDerivative_serreDerivative hd k
  have hQ := IsQuasimodular.form hA
  have hW := (((((IsQuasimodular.two.mul .two).mul hQ).smul (intCast_mem R k)).add
    ((IsQuasimodular.form (isFormOver_E₄ R)).mul hQ)).sub
    ((IsQuasimodular.two.mul (hQ.deriv hR)).smul (ofNat_mem R 24))).smul (pow_mem (inv_twelve_mem hR) 2)
  have h2 : HasFourierSeriesOver R (q⁻¹ • D (D A)) := by
    have h := hasFourierSeriesOver_deriv (hasFourierSeriesOver_deriv h1)
    have hd1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (1 : ℍ → ℂ) := mdifferentiable_const
    rwa [normalizedDerivOfComplex_smul _ _ (hd.sub hd1), normalizedDerivOfComplex_sub _ _ hd hd1,
      show D 1 = 0 from normalizedDerivOfComplex_const 1, sub_zero,
      normalizedDerivOfComplex_smul _ _ (normalizedDerivOfComplex_mdifferentiable hd)] at h
  have hB : IsFormOver R (k + 2 + 2)
      (q⁻¹ • (serreDerivative (k + 2) (serreDerivative k A) + (12 : ℂ)⁻¹ ^ 2 • (⇑E₄ * A))) := by
    refine HasFourierSeriesOver.isFormOver ?_ fun γ => ?_
    · rw [e, hk, smul_add q⁻¹, inv_smul_smul₀ hq]
      exact h2.add hW.hasFourierSeriesOver
    · have h := serreDerivative_slash_invariant (serreDerivative_mdifferentiable k hd)
        (serreDerivative_slash_invariant hd (hinv γ))
      rw [Int.cast_add, Int.cast_ofNat] at h
      rw [ModularForm.SL_smul_slash, SlashAction.add_slash, ModularForm.SL_smul_slash, h,
        show k + 2 + 2 = 4 + k by ring, ModularForm.mul_slash_SL2, modularForm_slash, hinv]
  refine ⟨_, (IsQuasimodular.form hB).sub hW, ?_⟩
  rw [smul_sub q, smul_inv_smul₀ hq, e, hk, add_sub_cancel_right]

variable {q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]}

theorem isCoefficientRing_of_supersingular (hj : IsSupersingularPlace j) :
    IsCoefficientRing (integersAt j) :=
  isCoefficientRing_integersAt j (le_trans (by norm_num) hj.seven_le)

theorem IsQuasimodular.norm_iterate_le (hf : IsQuasimodular (integersAt j) f)
    (hj : IsSupersingularPlace j) (n : ℕ) : ‖j (D^[n] f UpperHalfPlane.I)‖ ≤ 1 :=
  have hR := isCoefficientRing_of_supersingular hj
  (hf.iterate hR n).value_mem hR hj.two hj.four.le (E₆_apply_I ▸ zero_mem _)

theorem IsQuasimodular.norm_iterate_smul_lt (hf : IsQuasimodular (integersAt j) f)
    (hj : IsSupersingularPlace j) {c : ℂ} (hc : ‖j c‖ < 1) (n : ℕ) :
    ‖j (D^[n] (c • f) UpperHalfPlane.I)‖ < 1 := by
  rw [iterate_deriv_smul hf.mdifferentiable, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf.norm_iterate_le hj n)).trans_lt hc

theorem norm_deriv_E₆ (hj : IsSupersingularPlace j) : ‖j (D E₆ UpperHalfPlane.I)‖ = 1 := by
  have h2 : ‖j 2‖ = 1 := norm_map_natCast j (n := 2)
    (Nat.not_dvd_of_pos_of_lt two_pos (lt_of_lt_of_le (by norm_num) hj.seven_le))
  simp [normalizedDerivOfComplex_E₆, E₆_apply_I, h2, hj.four]

private theorem norm_add_lt_one {x y : ℂ} (hx : ‖j x‖ < 1) (hy : ‖j y‖ < 1) : ‖j (x + y)‖ < 1 := by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

theorem exists_tendsto_norm_lt_one (hj : IsSupersingularPlace j) {n b : ℕ} (hk : k < 6 * n)
    (hb : b + n ≤ q) (hf : f ∈ isobaric (integersAt j) k)
    (h : ∀ m, ‖j (D^[m] (⇑E₆ ^ b * f) UpperHalfPlane.I)‖ < 1) :
    ∃ c, Tendsto f atImInfty (𝓝 c) ∧ ‖j c‖ < 1 := by
  induction n generalizing k b f with
  | zero =>
    rw [isobaric_of_neg hk, Submodule.mem_bot] at hf
    exact ⟨0, hf ▸ tendsto_const_nhds, by simp⟩
  | succ n ih =>
    have hd := (isFormOver_of_mem_isobaric hf).mdifferentiable
    have h6 := isFormOver_E₆ (integersAt j)
    obtain ⟨⟨c, hcR⟩, g, hg, e⟩ := exists_eq_add_E₆_mul hf
    generalize (k / 4).toNat = a at e
    change f = c • _ + _ at e
    have hc : ‖j c‖ < 1 := by
      have hb' := h b
      rw [iterate_deriv_pow_mul h6.mdifferentiable hd E₆_apply_I, map_mul, map_mul, norm_mul, norm_mul,
        norm_map_natCast j (by rw [Nat.Prime.dvd_factorial Fact.out]; omega)] at hb'
      simpa [norm_deriv_E₆ hj, e, E₆_apply_I, hj.four] using hb'
    have hm := IsQuasimodular.form ((h6.pow b).mul ((isFormOver_E₄ _).pow a))
    obtain ⟨d, hgd, hd⟩ := ih (b := b + 1) (by omega) (by omega) hg fun m => by
      rw [show ⇑E₆ ^ (b + 1) * g = ⇑E₆ ^ b * f - c • (⇑E₆ ^ b * ⇑E₄ ^ a) by
          rw [e, ← mul_smul_comm]; ring,
        iterate_deriv_sub ((h6.pow b).mdifferentiable.mul hd) (hm.smul hcR).mdifferentiable,
        Pi.sub_apply, sub_eq_add_neg]
      exact norm_add_lt_one (h m) (by simpa using hm.norm_iterate_smul_lt hj hc m)
    have t4 : Tendsto E₄ atImInfty (𝓝 1) := EisensteinSeries.tendsto_E_atImInfty
    have t6 : Tendsto E₆ atImInfty (𝓝 1) := EisensteinSeries.tendsto_E_atImInfty
    rw [e]
    exact ⟨_, ((t4.pow a).const_mul c).add (t6.mul hgd), by simpa using norm_add_lt_one hc hd⟩

variable (j)

theorem inv_mul_bernoulli_mem {k : ℕ} (hk : k + 1 = q) (he : Even k) :
    ((q : ℂ) * bernoulli k)⁻¹ ∈ integersAt j := by
  have hq : q.Prime := Fact.out
  obtain ⟨m, rfl⟩ := he.two_dvd
  have hv := Bernoulli.padicValRat_bernoulli (p := q) (k := m) (by have := hq.two_le; omega)
    (by simp [← hk])
  have h0 : bernoulli (2 * m) ≠ 0 := fun h => by simp [h] at hv
  change ‖j _‖ ≤ 1
  rw [map_inv₀, map_mul, norm_inv, norm_mul, ← Rat.cast_natCast, norm_map_ratCast, norm_map_ratCast,
    Rat.cast_natCast, Padic.norm_p, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h0, hv]
  simp [hq.ne_zero]

theorem hasFourierSeriesOver_eisenstein_sub_one {k : ℕ} (h3 : 3 ≤ k) (hk : k + 1 = q) (he : Even k) :
    HasFourierSeriesOver (integersAt j) ((q : ℂ)⁻¹ • (⇑(ModularForm.E h3) - 1)) := by
  refine (((hasQSeries_qExpansion _).sub (hasQSeries_one 1)).smul _).hasFourierSeriesOver fun n => ?_
  rw [PowerSeries.coeff_C_mul, map_sub, EisensteinSeries.E_qExpansion_coeff h3 he, PowerSeries.coeff_one]
  split_ifs
  · simp
  convert mul_mem (inv_mul_bernoulli_mem j hk he)
    (intCast_mem _ (-2 * k * ArithmeticFunction.sigma (k - 1) n)) using 1
  push_cast
  ring

theorem inv_mul_pow_sub_one_mem {a d : ℚ} (ha : (a : ℂ) ∈ integersAt j) (hd : (d : ℂ) ∈ integersAt j)
    (h : a * d = 1) : (q : ℂ)⁻¹ * ((a : ℂ) ^ (q - 1) - 1) ∈ integersAt j := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ_[q], (x : ℚ_[q]) = a := ⟨⟨a, (norm_map_ratCast j a).ge.trans ha⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[q], (y : ℚ_[q]) = d := ⟨⟨d, (norm_map_ratCast j d).ge.trans hd⟩, rfl⟩
  have hxy : x * y = 1 := PadicInt.ext (by rw [PadicInt.coe_mul, hx, hy, ← Rat.cast_mul, h]; simp)
  obtain ⟨z, hz⟩ : (q : ℤ_[q]) ∣ x ^ (q - 1) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one ((IsUnit.of_mul_eq_one y hxy).map _).ne_zero
  have hz' : (a : ℚ_[q]) ^ (q - 1) - 1 = q * z := by
    simpa [hx] using congrArg (fun w : ℤ_[q] => (w : ℚ_[q])) hz
  have e := norm_map_ratCast j ((q : ℚ)⁻¹ * (a ^ (q - 1) - 1))
  push_cast at e
  rw [hz', inv_mul_cancel_left₀ (NeZero.ne _)] at e
  exact e.trans_le z.2

variable {j}

theorem isFormOver_slash_sub (hR : IsCoefficientRing (integersAt j)) (hk : k = (q - 1 : ℕ))
    (hA : IsFormOver (integersAt j) k A) (hinv : ∀ γ : SL(2, ℤ), A ∣[k] γ = A)
    (h1 : HasFourierSeriesOver (integersAt j) ((q : ℂ)⁻¹ • (A - 1))) {χ : SL(2, ℚ)}
    (hχ : HasEntriesIn (integersAt j) χ) :
    IsFormOver (integersAt j) k ((q : ℂ)⁻¹ • (A ∣[k] toReal χ - A)) := by
  refine ⟨((((isFormOver_slash hR hχ hA).sub hA).mono le_top).smul (Subring.mem_top _)).finite,
    fun γ => ?_⟩
  obtain ⟨δ, t, ht, h, e⟩ := hχ.exists_triangular γ
  rw [ModularForm.SL_smul_slash, sub_slash, e, hinv, hinv]
  convert ((hasFourierSeriesOver_slash_triangular hR h1 ht h k).sub h1).add
    (.const (inv_mul_pow_sub_one_mem j (h 0 0) (h 1 1) (diagonal_mul_of_triangular ht))) using 1
  ext τ
  simp only [slash_triangular ht, hk, zpow_natCast, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.one_apply, Function.comp_apply, smul_eq_mul]
  ring

end Forms

open Forms

theorem hasseStep : HasseStep := by
  intro q _ j hj
  have hR := isCoefficientRing_of_supersingular hj
  have h4 := hj.mod_four
  have h7 := hj.seven_le
  have hq : (q : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = q := ⟨q - 1, by omega⟩
  have h3 : 3 ≤ k := by omega
  have he : Even k := Nat.even_iff.mpr (by omega)
  have h1 := hasFourierSeriesOver_eisenstein_sub_one j h3 hk he
  have hinv := modularForm_slash (ModularForm.E h3)
  have hlim := EisensteinSeries.tendsto_E_atImInfty h3 he
  generalize ⇑(ModularForm.E h3) = A at h1 hinv hlim
  have hA : IsFormOver (integersAt j) k A := HasFourierSeriesOver.isFormOver
    (by simpa only [smul_inv_smul₀ hq, sub_add_cancel] using (h1.smul (natCast_mem _ q)).add .one) hinv
  have h0 := apply_I_eq_zero hinv (by omega)
  refine ⟨k, A, hA, hinv, h0, ?_, fun l χ hl hχ => isFormOver_slash_sub hR (by omega) hA hinv h1
    (hasEntriesIn_of_isIntegralAway (by rintro rfl; simp at hl) (inv_natCast_mem_integersAt j hl) hχ)⟩
  refine le_antisymm ((IsQuasimodular.form hA).norm_iterate_le hj 1) (not_lt.mp fun hlt => ?_)
  obtain ⟨g, hg, e⟩ := exists_deriv_deriv_eq_smul hR hq (by exact_mod_cast hk) hA hinv h1
  have hq1 : ‖j q‖ < 1 := by
    rw [← Rat.cast_natCast, norm_map_ratCast, Rat.cast_natCast]
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc, hc1⟩ := exists_tendsto_norm_lt_one hj (n := q) (b := 0) (by omega) (by omega)
    (mem_isobaric hR hA.hasFourierSeriesOver hinv) <| by
    rw [pow_zero, one_mul]
    rintro (_ | _ | m)
    · simp [h0]
    · exact hlt
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      exact hg.norm_iterate_smul_lt hj hq1 m
  simp [tendsto_nhds_unique hc hlim] at hc1

end MainClauses.AnabelianReciprocity.ProP.Seeds
