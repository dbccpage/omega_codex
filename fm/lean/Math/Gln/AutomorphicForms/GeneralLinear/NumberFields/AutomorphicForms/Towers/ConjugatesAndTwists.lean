import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Complex ComplexConjugate AutomorphicGLn.Statement NumberField IsDedekindDomain Matrix RamanujanBound.Statement
open scoped AdeleRing

noncomputable section
namespace GeneralLinearForms.Link.R
namespace EigenformConjugatesTwists
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {φ : GL (Fin n) 𝔸[E] → ℂ} {v : HeightOneSpectrum (𝓞 E)} {α : Fin n → ℂ}

theorem cusp_conj (h : IsCuspForm φ) : IsCuspForm fun g => conj (φ g) where
  ne_zero e := h.ne_zero (funext fun g => by simpa using congrFun e g)
  continuous := continuous_conj.comp h.continuous
  bounded := h.bounded.imp fun C hC g => by simpa using hC g
  left γ g := by rw [h.left]
  cuspidal μ _ k h0 hn g := by rw [integral_conj, h.cuspidal μ k h0 hn g, map_zero]

theorem satake_conj (h : HasSatake v φ α) : HasSatake v (fun g => conj (φ g)) fun i => conj (α i) where
  unramified k hk g := by simp only [h.unramified k hk g]
  hecke ϖ hϖ j h1 hn g := by
    have e := congrArg conj (h.hecke ϖ hϖ j h1 hn g)
    have m : ∀ {ι : Sort _} (f : ι → ℂ), conj (∑ᶠ i, f i) = ∑ᶠ i, conj (f i) := fun f =>
      (starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective f
    have m' : ∀ {ι : Prop} (f : ι → ℂ), conj (∑ᶠ i, f i) = ∑ᶠ i, conj (f i) := fun f =>
      (starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective f
    rw [m] at e
    simp only [m'] at e
    rw [e]
    simp only [map_mul, map_pow, conj_ofReal, map_sum, map_prod]

open Grand.Edge Grand.Jacquet

theorem cusp_twist (h : IsCuspForm φ) (t : ℝ) : IsCuspForm fun g => power (t * I) g * φ g where
  ne_zero e := h.ne_zero (funext fun g => (mul_eq_zero.1 (congrFun e g)).resolve_left (power_ne_zero _ _))
  continuous := (continuous_power _).mul h.continuous
  bounded := h.bounded.imp fun C hC g => by
    rw [norm_mul, norm_power]
    simpa using hC g
  left γ g := by
    have := power_global (t * I) γ
    rw [h.left, power_mul]
    congr 1
    exact (congrArg (· * _) this).trans (one_mul _)
  cuspidal μ _ k h0 hn g := by
    have u : ∀ x, power (t * I) (unipotent k x * g) = power (t * I) g := fun x => by
      rw [power_mul, power, detPos_unipotent]
      simp
    simp only [u]
    rw [MeasureTheory.integral_const_mul, h.cuspidal μ k h0 hn g, mul_zero]

theorem power_heckeMatrix (z : ℂ) {ϖ : (v.adicCompletion E)ˣ} (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) {j : ℕ} (hn : j ≤ n) :
    power z (matrixAt v (heckeMatrix (n := n) ϖ j)) = ((v.asIdeal.absNorm : ℂ) ^ (-z)) ^ j := by
  have a := (SteinbergRankThree.pos_atFin ϖ).symm.trans (GaussianFoundations.HeckeCharacters₂.pos_atFin hϖ)
  have q : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  have d : (heckeMatrix (n := n) ϖ j).1.det = ϖ.1 ^ j := by
    rw [SteinbergForms.Analysis.Standard.val_heckeMatrix, det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Fin.card_filter_val_lt, min_eq_right hn]
  rw [power, RamanujanBound.Change.Constant.detPos_at, d, norm_pow, Real.log_pow, ← mul_neg, a, cpow_def_of_ne_zero q, ← exp_nat_mul,
    GaussianFoundations.Ideles.pnorm, ← natCast_log]
  push_cast
  ring_nf

theorem satake_twist (h : HasSatake v φ α) (z : ℂ) :
    HasSatake v (fun g => power z g * φ g) fun i => α i * (v.asIdeal.absNorm : ℂ) ^ (-z) where
  unramified k hk g := by simp only [h.unramified k hk g, power_mul, power_matrixAt hk, mul_one]
  hecke ϖ hϖ j h1 hn g := by
    have o : ∀ x ∈ MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v),
        power z (g * matrixAt v x.out) * φ (g * matrixAt v x.out) =
          power z g * ((v.asIdeal.absNorm : ℂ) ^ (-z)) ^ j * φ (g * matrixAt v x.out) := by
      rintro _ ⟨k, rfl⟩
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n v) (k.1 * heckeMatrix ϖ j)
      congr 1
      rw [power_mul]
      congr 1
      refine (congrArg (fun y => power z (matrixAt v y)) hl).trans ?_
      simp only [map_mul, power_mul, power_matrixAt k.2, power_matrixAt l.2, power_heckeMatrix z hϖ hn, one_mul, mul_one]
    have s : ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i * (v.asIdeal.absNorm : ℂ) ^ (-z) =
        (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i) * ((v.asIdeal.absNorm : ℂ) ^ (-z)) ^ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
    rw [finsum_mem_congr rfl o, ← mul_finsum_mem, h.hecke ϖ hϖ j h1 hn g, s]
    ring

end EigenformConjugatesTwists

theorem s_cl : St_cl := by
  rintro k _ _ a ⟨n, hn, f, hf⟩
  refine ⟨⟨n, hn, ⟨_, f.S, _, EigenformConjugatesTwists.cusp_conj f.cusp, fun p hp => EigenformConjugatesTwists.satake_conj (f.satake p hp)⟩, hf.mono fun v h => ?_⟩,
    fun t => ⟨n, hn, ⟨_, f.S, _, EigenformConjugatesTwists.cusp_twist f.cusp t, fun p hp => EigenformConjugatesTwists.satake_twist (f.satake p hp) (t * I)⟩, hf.mono fun v h => ?_⟩⟩ <;>
  · simp only [h, FormsAsCovers.Statement.params, Multiset.map_map]
    rfl

end GeneralLinearForms.Link.R
