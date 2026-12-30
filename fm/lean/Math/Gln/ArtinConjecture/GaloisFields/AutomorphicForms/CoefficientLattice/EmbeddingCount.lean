import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding

section count
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E]

theorem lt_exp_neg_one {a : WithZero (Multiplicative ℤ)} (ha : a < WithZero.exp (-1)) :
    a ≤ WithZero.exp (-2) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
  rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at ha
  omega

theorem lt_one_le {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  omega

theorem val_p (w : HeightOneSpectrum (𝓞 E)) (h1 : (p : 𝓞 E) ∈ w.asIdeal) (h2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2) :
    w.valuation E (p : E) = WithZero.exp (-1) := by
  have e : (p : E) = algebraMap (𝓞 E) E (p : 𝓞 E) := by simp
  rw [e, HeightOneSpectrum.valuation_of_algebraMap]
  apply le_antisymm
  · have := (w.intValuation_le_pow_iff_mem (p : 𝓞 E) 1).2 (by simpa using h1)
    simpa using this
  · by_contra hc
    push Not at hc
    exact h2 ((w.intValuation_le_pow_iff_mem _ 2).1 (by simpa using lt_exp_neg_one hc))

theorem res_span (w : HeightOneSpectrum (𝓞 E)) (f : ℕ) (hpw : (p : 𝓞 E) ∈ w.asIdeal)
    (hf : Ideal.absNorm w.asIdeal = p ^ f) :
    ∃ b : Fin f → 𝓞 E, ∀ a : 𝓞 E, ∃ c : Fin f → ℤ, a - ∑ i, (c i : 𝓞 E) * b i ∈ w.asIdeal := by
  classical
  haveI := w.isMaximal
  letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = p ^ f := by
    rw [← hf, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ hp.out.ne_zero)
  letI : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  haveI : CharP (𝓞 E ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [show ((p : ℕ) : 𝓞 E ⧸ w.asIdeal) = Ideal.Quotient.mk _ (p : 𝓞 E) by simp]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpw)
  letI : Algebra (ZMod p) (𝓞 E ⧸ w.asIdeal) := ZMod.algebra _ p
  have hr : Module.finrank (ZMod p) (𝓞 E ⧸ w.asIdeal) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓞 E ⧸ w.asIdeal)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  haveI : Module.Finite (ZMod p) (𝓞 E ⧸ w.asIdeal) := Module.Finite.of_finite
  let bb := Module.finBasisOfFinrankEq (ZMod p) (𝓞 E ⧸ w.asIdeal) hr
  choose b hb using fun i => Ideal.Quotient.mk_surjective (I := w.asIdeal) (bb i)
  refine ⟨b, fun a => ?_⟩
  set r := bb.repr (Ideal.Quotient.mk w.asIdeal a) with hrdef
  refine ⟨fun i => ((r i).val : ℤ), ?_⟩
  have hs : Ideal.Quotient.mk w.asIdeal a = ∑ i, r i • bb i := (bb.sum_repr _).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, hs, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hb, Algebra.smul_def]
  congr 1
  rw [map_intCast, Int.cast_natCast, ZMod.natCast_val]
  rfl

end count

section count2
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E]

theorem step (w : HeightOneSpectrum (𝓞 E)) {f : ℕ} (b : Fin f → 𝓞 E)
    (hb : ∀ a : 𝓞 E, ∃ c : Fin f → ℤ, a - ∑ i, (c i : 𝓞 E) * b i ∈ w.asIdeal)
    (hv : w.valuation E (p : E) = WithZero.exp (-1)) (x : E) (hx : w.valuation E x ≤ 1) :
    ∃ (c : Fin f → ℤ) (x' : E), w.valuation E x' ≤ 1 ∧ x = ∑ i, (c i : E) * (b i : E) + p * x' := by
  classical
  haveI := w.isMaximal
  letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have hd : Ideal.Quotient.mk w.asIdeal (d : 𝓞 E) ≠ 0 := fun h => d.2 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (I := w.asIdeal) (Ideal.Quotient.mk w.asIdeal (d : 𝓞 E))⁻¹
  have h1 : 1 - (d : 𝓞 E) * d' ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hd', mul_inv_cancel₀ hd, map_one, sub_self]
  obtain ⟨c, hc⟩ := hb (n * d')
  set y := x - ∑ i, (c i : E) * (b i : E) with hy
  have e : y = x * (algebraMap _ E (1 - (d : 𝓞 E) * d')) +
      algebraMap _ E (n * d' - ∑ i, (c i : 𝓞 E) * b i) := by
    simp only [hy, map_sub, map_mul, map_one, map_sum, map_intCast, ← hnd]
    ring
  have hy1 : w.valuation E y < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) ((w.valuation_lt_one_iff_mem _).2 h1)
    · exact (w.valuation_lt_one_iff_mem _).2 hc
  have hy2 := lt_one_le hy1
  have p0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨c, y * (p : E)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, hv]
    calc w.valuation E y * (WithZero.exp (-1))⁻¹ ≤ WithZero.exp (-1) * (WithZero.exp (-1))⁻¹ :=
          mul_le_mul_left hy2 _
      _ = 1 := mul_inv_cancel₀ (by simp)
  · rw [mul_comm y, ← mul_assoc, mul_inv_cancel₀ p0, one_mul, hy]
    ring

theorem iter (w : HeightOneSpectrum (𝓞 E)) {f : ℕ} (b : Fin f → 𝓞 E)
    (hb : ∀ a : 𝓞 E, ∃ c : Fin f → ℤ, a - ∑ i, (c i : 𝓞 E) * b i ∈ w.asIdeal)
    (hv : w.valuation E (p : E) = WithZero.exp (-1)) (N : ℕ) : ∀ x : E, w.valuation E x ≤ 1 →
    ∃ (c : Fin f → ℤ) (x' : E), w.valuation E x' ≤ 1 ∧ x = ∑ i, (c i : E) * (b i : E) + (p : E) ^ N * x' := by
  induction N with
  | zero => exact fun x hx => ⟨0, x, hx, by simp⟩
  | succ N ih =>
    intro x hx
    obtain ⟨c, x₁, h₁, e₁⟩ := ih x hx
    obtain ⟨c', x₂, h₂, e₂⟩ := step w b hb hv x₁ h₁
    refine ⟨fun i => c i + (p : ℤ) ^ N * c' i, x₂, h₂, ?_⟩
    rw [e₁, e₂]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, pow_succ, mul_assoc]
    ring

theorem count_le (w : HeightOneSpectrum (𝓞 E)) (f : ℕ) (h1 : (p : 𝓞 E) ∈ w.asIdeal)
    (h2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2) (hf : Ideal.absNorm w.asIdeal = p ^ f) (T : Finset (E →+* Ql p))
    (hT : ∀ τ ∈ T, DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w) : T.card ≤ f := by
  classical
  obtain ⟨b, hb⟩ := res_span w f h1 hf
  have hv := val_p w h1 h2
  by_contra hlt
  push Not at hlt
  let v : T → (Fin f → Ql p) := fun τ i => τ.1 (b i : E)
  have hni : ¬ LinearIndependent (Ql p) v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hs, τ₀, hne⟩ := Fintype.not_linearIndependent_iff.1 hni
  have hs' : ∀ i, ∑ τ : T, g τ * τ.1 (b i : E) = 0 := fun i => by
    have := congrFun hs i
    simpa [v, Finset.sum_apply] using this
  have hτ : ∀ τ : T, ∀ x : E, w.valuation E x ≤ 1 → ‖τ.1 x‖ ≤ 1 := fun τ x hx => by
    have := (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff τ.1 x).1
    rw [hT τ.1 τ.2] at this
    exact this hx
  have key1 : ∀ x : E, w.valuation E x ≤ 1 → ∑ τ : T, g τ * τ.1 x = 0 := by
    intro x hx
    by_contra hS
    have hS0 : 0 < ‖∑ τ : T, g τ * τ.1 x‖ := norm_pos_iff.2 hS
    have hM : 0 ≤ ∑ τ : T, ‖g τ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hS0 (by linarith : (0 : ℝ) < ∑ τ : T, ‖g τ‖ + 1))
      (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))
    obtain ⟨c, x', hx', e⟩ := iter w b hb hv N x hx
    have hSe : ∑ τ : T, g τ * τ.1 x = (p : Ql p) ^ N * ∑ τ : T, g τ * τ.1 x' := by
      have h3 : ∀ τ : T, τ.1 x = ∑ i, (c i : Ql p) * τ.1 (b i : E) + (p : Ql p) ^ N * τ.1 x' := fun τ => by
        rw [e]
        simp [map_sum]
      simp only [h3, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h4 : ∑ τ : T, ∑ i, g τ * ((c i : Ql p) * τ.1 (b i : E)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have := hs' i
        calc ∑ τ : T, g τ * ((c i : Ql p) * τ.1 (b i : E)) = (c i : Ql p) * ∑ τ : T, g τ * τ.1 (b i : E) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [this, mul_zero]
      rw [h4, zero_add]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hb2 : ‖∑ τ : T, g τ * τ.1 x'‖ ≤ ∑ τ : T, ‖g τ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hτ τ x' hx')
    have : ‖∑ τ : T, g τ * τ.1 x‖ ≤ ‖(p : Ql p)‖ ^ N * ∑ τ : T, ‖g τ‖ := by
      rw [hSe, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left hb2 (pow_nonneg (norm_nonneg _) _)
    rw [lt_div_iff₀ (by linarith)] at hN
    nlinarith [pow_nonneg (norm_nonneg (p : Ql p)) N]
  have key2 : ∀ x : E, ∑ τ : T, g τ * τ.1 x = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have hx0 : w.valuation E x ≠ 0 := by simpa using x0
    set L := WithZero.log (w.valuation E x)
    have hk : w.valuation E ((p : E) ^ L.toNat * x) ≤ 1 := by
      rw [map_mul, map_pow, hv, ← WithZero.exp_log hx0, ← WithZero.exp_nsmul, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_le_exp]
      have := Int.self_le_toNat L
      first | omega | (rw [nsmul_eq_mul]; omega) | (simp only [nsmul_eq_mul, mul_neg, mul_one]; omega) | (simp; omega)
    have := key1 _ hk
    simp only [map_mul, map_pow, map_natCast] at this
    have e2 : ∑ τ : T, g τ * ((p : Ql p) ^ L.toNat * τ.1 x) = (p : Ql p) ^ L.toNat * ∑ τ : T, g τ * τ.1 x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
  have hli := (linearIndependent_monoidHom E (Ql p)).comp (fun τ : T => (τ.1 : E →* Ql p))
    (fun a b h => Subtype.ext (RingHom.ext fun x => DFunLike.congr_fun h x))
  have := Fintype.linearIndependent_iff.1 hli g (funext fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    exact key2 x)
  exact hne (this τ₀)
end count2
end ArtinGaloisProofs.CoefficientPlaceEmbedding
