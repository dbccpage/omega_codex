import Gln.ForMathlib.NumberField.Order

open NumberField IsDedekindDomain
open scoped NNReal

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def IsDedekindDomain.HeightOneSpectrum.normalizedLogNorm (𝔭 : HeightOneSpectrum (𝓞 K)) : ℝ :=
  𝔭.logNorm / Module.finrank ℚ K

theorem IsDedekindDomain.HeightOneSpectrum.normalizedLogNorm_pos (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 < 𝔭.normalizedLogNorm :=
  div_pos 𝔭.logNorm_pos (mod_cast Module.finrank_pos)

def IsDedekindDomain.HeightOneSpectrum.nnord (𝔭 : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) : ℝ≥0 :=
  ⟨𝔭.ord (a : K), mod_cast 𝔭.ord_algebraMap_nonneg a⟩

theorem IsDedekindDomain.HeightOneSpectrum.coe_nnord (𝔭 : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    (𝔭.nnord a : ℝ) = 𝔭.ord (a : K) := rfl

theorem IsDedekindDomain.HeightOneSpectrum.nnord_mul (𝔭 : HeightOneSpectrum (𝓞 K)) {a b : 𝓞 K}
    (ne : a * b ≠ 0) : 𝔭.nnord (a * b) = 𝔭.nnord a + 𝔭.nnord b :=
  NNReal.eq <| by simp [coe_nnord, 𝔭.ord_mul, left_ne_zero_of_mul ne, right_ne_zero_of_mul ne]

theorem IsDedekindDomain.HeightOneSpectrum.nnord_pow (𝔭 : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K)
    (n : ℕ) : 𝔭.nnord (a ^ n) = n * 𝔭.nnord a :=
  NNReal.eq <| by simp [coe_nnord, 𝔭.ord_pow]

def NumberField.primeSupport (u : 𝓞 K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (HeightOneSpectrum.hasFiniteSupport_ord (u : K)).toFinset

theorem NumberField.mem_primeSupport {u : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primeSupport u ↔ 𝔭.ord (u : K) ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem NumberField.mem_primeSupport_iff_nnord {u : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primeSupport u ↔ 𝔭.nnord u ≠ 0 := by
  rw [mem_primeSupport, ← Int.cast_ne_zero (α := ℝ), ← 𝔭.coe_nnord, NNReal.coe_ne_zero]

theorem NumberField.nnord_eq_zero {u : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (notMem : 𝔭 ∉ primeSupport u) : 𝔭.nnord u = 0 :=
  mem_primeSupport_iff_nnord.not_left.1 notMem

theorem IsCoprime.disjoint_primeSupport {u v : 𝓞 K} (h : IsCoprime u v) :
    Disjoint (primeSupport u) (primeSupport v) := by
  have mem {u : 𝓞 K} {𝔭} (h : 𝔭 ∈ primeSupport u) : u ∈ 𝔭.asIdeal :=
    (𝔭.one_le_ord_algebraMap_iff (K := K) fun zero => by simp [mem_primeSupport, zero] at h).1
      ((𝔭.ord_algebraMap_nonneg _).lt_of_ne' (mem_primeSupport.1 h))
  exact Finset.disjoint_left.2 fun 𝔭 hu hv =>
    𝔭.isPrime.notMem_of_isCoprime_of_mem h (mem hu) (mem hv)

theorem NumberField.meanLogAbs_eq_sum_of_subset {u : 𝓞 K} {s} (subset : primeSupport u ⊆ s) :
    meanLogAbs (u : K) = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.nnord u := by
  rw [← primeAverage_ord, primeAverage_eq_sum fun 𝔭 notMem ↦ mod_cast
    mem_primeSupport.not_left.1 (mt (@subset 𝔭) notMem), Finset.sum_div]
  exact Finset.sum_congr rfl fun 𝔭 _ ↦ by
    rw [HeightOneSpectrum.normalizedLogNorm, mul_div_assoc, mul_comm, 𝔭.coe_nnord]

theorem NumberField.meanLogAbs_eq_sum (u : 𝓞 K) :
    meanLogAbs (u : K) = ∑ 𝔭 ∈ primeSupport u, 𝔭.normalizedLogNorm * 𝔭.nnord u :=
  meanLogAbs_eq_sum_of_subset subset_rfl

theorem IsDedekindDomain.HeightOneSpectrum.nnord_le_of_mem_span
    (𝔭 : HeightOneSpectrum (𝓞 K)) {u v m : 𝓞 K}
    (ne : m ≠ 0) (mem : m ∈ Ideal.span {u, v}) (le : 𝔭.nnord u ≤ 𝔭.nnord v) :
      𝔭.nnord u ≤ 𝔭.nnord m := by
  have le_iff {x} (ne : x ≠ 0) : 𝔭.nnord u ≤ 𝔭.nnord x ↔ x ∈ 𝔭.asIdeal ^ (𝔭.ord (u : K)).toNat := by
    rw [← 𝔭.natCast_le_ord_algebraMap_iff (K := K) ne,
      Int.toNat_of_nonneg (𝔭.ord_algebraMap_nonneg _)]
    exact Int.cast_le (R := ℝ)
  have mem_pow {x} (le : 𝔭.nnord u ≤ 𝔭.nnord x) : x ∈ 𝔭.asIdeal ^ (𝔭.ord (u : K)).toNat :=
    (eq_or_ne x 0).elim (· ▸ zero_mem _) (le_iff · |>.1 le)
  exact (le_iff ne).2 (Ideal.span_le.2 (Set.pair_subset (mem_pow le_rfl) (mem_pow le)) mem)
