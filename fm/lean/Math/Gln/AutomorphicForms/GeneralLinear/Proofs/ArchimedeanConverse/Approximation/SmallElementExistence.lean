import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology nonZeroDivisors NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmallElementsIntegralOffPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem one_lt_N (w : Pl k) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem small (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (C V : ℝ≥0∞) (hC : C ≠ ⊤) (hV : 0 < V) : ∃ j : ℕ, ENNReal.ofReal (x ^ j) * C < V := by
  have t1 : Tendsto (fun j : ℕ => ENNReal.ofReal (x ^ j)) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  have t2 := ENNReal.Tendsto.mul_const (b := C) t1 (Or.inr hC)
  rw [ENNReal.ofReal_zero, zero_mul] at t2
  exact (t2.eventually_lt_const hV).exists

theorem off (u v : Pl k) (hv : v ≠ u) (j : ℕ) (a : k) (ha : a ∈ ((u.asIdeal : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ j) : v.valuation k a ≤ 1 := by
  have hJ : (u.asIdeal : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 u.ne_bot
  obtain ⟨c, hcu, hcv⟩ : ∃ c ∈ u.asIdeal, c ∉ v.asIdeal := by
    by_contra hc
    push Not at hc
    have hle : u.asIdeal ≤ v.asIdeal := hc
    exact hv (HeightOneSpectrum.ext ((u.isMaximal.eq_of_le v.isPrime.ne_top hle).symm))
  have h1 : (algebraMap (𝓞 k) k c) ^ j ∈ (u.asIdeal : FractionalIdeal (𝓞 k)⁰ k) ^ j := by
    rw [← FractionalIdeal.coeIdeal_pow, ← map_pow]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.pow_mem_pow hcu j)
  have h2 := FractionalIdeal.mul_mem_mul ha h1
  rw [← mul_pow, inv_mul_cancel₀ hJ, one_pow, FractionalIdeal.mem_one_iff] at h2
  obtain ⟨o, ho⟩ := h2
  have h3 : v.valuation k (algebraMap (𝓞 k) k o) ≤ 1 := v.valuation_le_one (K := k) o
  rw [ho, map_mul, map_pow, (v.valuation_eq_one_iff_notMem (K := k)).2 hcv, one_pow, mul_one] at h3
  exact h3

theorem pure (u : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ a : k, a ≠ 0 ∧ (∀ w : InfinitePlace k, w a < ε) ∧ ∀ v ≠ u, v.valuation k a ≤ 1 := by
  have hJ : (u.asIdeal : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 u.ne_bot
  let f : InfinitePlace k → ℝ≥0 := fun _ => ⟨ε, hε.le⟩
  have hV : 0 < volume (mixedEmbedding.convexBodyLT k f) := by
    rw [mixedEmbedding.convexBodyLT_volume, pos_iff_ne_zero]
    refine mul_ne_zero (by exact_mod_cast mixedEmbedding.convexBodyLTFactor_ne_zero k) ?_
    have hf : ∀ w, f w ≠ 0 := fun w e => hε.ne' (congrArg NNReal.toReal e)
    rw [ENNReal.coe_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (hf w)
  have hN := one_lt_N u
  have hN' : (1 : ℝ) < Ideal.absNorm u.asIdeal := by exact_mod_cast hN
  obtain ⟨j, hj⟩ := small ((Ideal.absNorm u.asIdeal : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hN') (mixedEmbedding.minkowskiBound k 1) _
    (mixedEmbedding.minkowskiBound_lt_top k 1).ne hV
  have hb : mixedEmbedding.minkowskiBound k ((Units.mk0 _ hJ)⁻¹ ^ j) < volume (mixedEmbedding.convexBodyLT k f) := by
    refine lt_of_eq_of_lt ?_ hj
    rw [mixedEmbedding.minkowskiBound, mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
      ENNReal.ofReal_one, one_mul, ← mul_assoc]
    congr 3
    simp [FractionalIdeal.coeIdeal_absNorm]
  obtain ⟨a, ha, a0, hw⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt k _ hb
  refine ⟨a, a0, fun w => hw w, fun v hv => off u v hv j a ?_⟩
  simpa using ha

end GeneralLinearForms.Proofs₂.SmallElementsIntegralOffPlace
