import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ValueP
variable {E : Type} [Field E] [NumberField E]

theorem prim : ∃ θ : 𝓞 E, θ ≠ 0 ∧ ∀ δ : Gal(E/ℚ), δ • θ = θ → δ = 1 := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  have : IsAlgebraic ℤ b.gen := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, s, hm, e⟩ := this.exists_nsmul_eq (𝓞 E)
  have k (δ : Gal(E/ℚ)) (h : δ • s = s) : δ = 1 := by
    have : δ (algebraMap _ E s) = algebraMap _ E s := congrArg (algebraMap _ E) h
    rw [← e, map_nsmul, nsmul_right_inj hm] at this
    exact AlgEquiv.coe_toAlgHom_injective (b.algHom_ext this)
  by_cases z : s = 0
  · exact ⟨1, one_ne_zero, fun δ _ => k δ (by rw [z, smul_zero])⟩
  · exact ⟨s, z, k⟩

theorem nonunit {θ : 𝓞 E} (h : θ ≠ 0) : ∃ k : ℕ, ¬IsUnit (1 + k * θ) ∧ 1 + k * θ ≠ 0 := by
  have : ∀ᶠ k : ℕ in atTop, ∀ w : InfinitePlace E, 1 < w ((1 + k * θ : 𝓞 E) : E) := by
    refine eventually_all.2 fun w => ?_
    have p : 0 < w (θ : E) := w.pos_iff.2 (by simpa using h)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop 2] with k hk
    have := w.1.add_le (1 + k * θ : E) (-1)
    rw [w.1.map_neg, map_one, add_neg_cancel_comm, map_mul] at this
    have n : w.1 k = k := w.map_natCast k
    rw [n] at this
    have : k * w (θ : E) ≤ w (1 + k * θ : E) + 1 := this
    push_cast
    linarith
  obtain ⟨k, hk⟩ := this.exists
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  refine ⟨k, fun u => ?_, fun z => by have := hk w; rw [z] at this; norm_num at this⟩
  obtain ⟨y, e⟩ := u.exists_right_inv
  have l (z : InfinitePlace E) : z (y : E) < 1 := by
    have : z ((1 + k * θ : 𝓞 E) : E) * z (y : E) = 1 := by rw [← map_mul, ← map_mul, e, map_one, map_one]
    nlinarith [hk z, apply_nonneg z (y : E)]
  exact (l w).not_ge (InfinitePlace.one_le_of_lt_one (right_ne_zero_of_mul_eq_one e) fun z _ => l z)

theorem prime : ∃ (v : HeightOneSpectrum (𝓞 E)) (b : 𝓞 E), b ∈ v.asIdeal ∧ ∀ δ : Gal(E/ℚ), δ ≠ 1 → δ • b ∉ v.asIdeal := by
  obtain ⟨θ, z, h⟩ := prim (E := E)
  let D := ∏ δ ∈ Finset.univ.erase (1 : Gal(E/ℚ)), (θ - δ • θ)
  have d : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun δ m e => Finset.ne_of_mem_erase m (h δ (sub_eq_zero.1 e).symm)
  let N := Ideal.absNorm (Ideal.span {D})
  have n : (N : 𝓞 E) ≠ 0 := by simpa [N] using d
  have dv : D ∣ N := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  obtain ⟨k, u, u'⟩ := nonunit (mul_ne_zero n z)
  obtain ⟨I, m, l⟩ := exists_max_ideal_of_mem_nonunits u
  refine ⟨⟨I, m.isPrime, fun e => u' (by simpa [e] using l)⟩, _, l, fun δ o l' => m.ne_top (I.eq_top_iff_one.2 ?_)⟩
  have a : (k : 𝓞 E) * N * (θ - δ • θ) ∈ I := by
    convert I.sub_mem l l' using 1
    have c (j : ℕ) : δ • (j : 𝓞 E) = j := map_natCast (MulSemiringAction.toRingHom _ _ δ) j
    simp only [smul_add, smul_mul', smul_one, c]; ring
  have b : (k : 𝓞 E) * N ∈ I := (m.isPrime.mem_or_mem a).elim id fun q =>
    I.mul_mem_left _ (I.mem_of_dvd ((Finset.dvd_prod_of_mem _ (by simpa using o)).trans dv) q)
  convert I.sub_mem l (I.mul_mem_right θ b) using 1
  ring

theorem uniformiser : ∃ (v : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E), v.intValuation a = WithZero.exp (-1) ∧ ∀ δ : Gal(E/ℚ), δ ≠ 1 → v.intValuation (δ • a) = 1 := by
  obtain ⟨v, b, m, h⟩ := prime (E := E)
  obtain ⟨π, e⟩ := v.intValuation_exists_uniformizer
  let c := π * ∏ δ ∈ Finset.univ.erase (1 : Gal(E/ℚ)), δ • b
  have hc : v.intValuation c = WithZero.exp (-1) := by
    rw [map_mul, e, map_prod, Finset.prod_eq_one fun δ o => HeightOneSpectrum.intValuation_eq_one_iff.2 (h δ (Finset.ne_of_mem_erase o)), mul_one]
  refine ⟨v, b ^ 2 + c, ?_, fun δ o => HeightOneSpectrum.intValuation_eq_one_iff.2 fun q => ?_⟩
  · rw [Valuation.map_add_eq_of_lt_right, hc]
    rw [hc]
    exact ((v.intValuation_le_pow_iff_mem _ 2).2 (Ideal.pow_mem_pow m 2)).trans_lt (WithZero.exp_lt_exp.2 (by norm_num))
  · have : δ • c ∈ v.asIdeal := by
      rw [smul_mul', Finset.smul_prod']
      refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (a := δ⁻¹) (by simpa using o)) ?_)
      rwa [smul_inv_smul]
    rw [smul_add, Ideal.add_mem_iff_left _ this, smul_pow'] at q
    exact h δ o (v.isPrime.mem_of_pow_mem _ q)

end GeneralLinearForms.Unique.ValueP

open GeneralLinearForms.Unique ValueP in
theorem GeneralLinearForms.Unique.s_value : St_value := by
  intro E _ _
  obtain ⟨v, a, h, k⟩ := uniformiser (E := E)
  refine ⟨a, fun z => ?_, fun m n x e σ => ?_⟩
  · obtain rfl : a = 0 := by simpa using z
    exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))
  have := congrArg (fun y => v.valuation E (σ⁻¹ y)) e
  simp only [map_prod, map_pow] at this
  have q (δ : Gal(E/ℚ)) : v.valuation E (σ⁻¹ (δ a)) = v.intValuation ((σ⁻¹ * δ) • a) := v.valuation_of_algebraMap ((σ⁻¹ * δ) • a)
  simp only [q] at this
  rw [Finset.prod_eq_single σ (fun δ _ o => by rw [k _ (by rwa [Ne, inv_mul_eq_one, eq_comm]), one_pow]) (by simp), inv_mul_cancel, one_smul, h] at this
  have := congrArg WithZero.log this
  simp only [WithZero.log_pow, WithZero.log_exp, smul_neg, nsmul_eq_mul, mul_one] at this
  exact Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨_, this⟩)
