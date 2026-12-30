import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.IdealsOfNorm
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem z_two_le (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

def primeIdealExponent (I : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)

theorem z_pow_dvd {I : Ideal (𝓞 K)} (hI : I ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal ^ primeIdealExponent K I v ∣ I := by
  have h := Multiset.prod_dvd_prod_of_le
    (Multiset.le_count_iff_replicate_le.1 (le_refl (primeIdealExponent K I v)))
  rw [Multiset.prod_replicate] at h
  exact h.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd

theorem z_factor {I : Ideal (𝓞 K)} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, primeIdealExponent K I v ≠ 0 → v ∈ T) :
    ∏ v ∈ T, v.asIdeal ^ primeIdealExponent K I v = I := by
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦ v.maxPowDividing I) ⊆ T := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    apply hT
    intro h0
    apply hv
    rw [v.maxPowDividing_eq_pow_multiset_count hI]
    unfold primeIdealExponent at h0
    rw [h0, pow_zero]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [v.maxPowDividing_eq_pow_multiset_count hI]
  rfl

theorem z_norm_rpow {I : Ideal (𝓞 K)} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, primeIdealExponent K I v ≠ 0 → v ∈ T) (s : ℝ) :
    (Ideal.absNorm I : ℝ) ^ (-s) =
      ∏ v ∈ T, ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ primeIdealExponent K I v := by
  conv_lhs => rw [← z_factor K hI T hT]
  rw [map_prod, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

theorem z_e_bound {I : Ideal (𝓞 K)} (hI : I ≠ 0) {N : ℕ} (hN : Ideal.absNorm I < N)
    (v : HeightOneSpectrum (𝓞 K)) : Ideal.absNorm v.asIdeal ^ primeIdealExponent K I v < N := by
  have hd := map_dvd Ideal.absNorm (z_pow_dvd K hI v)
  rw [map_pow] at hd
  have h0 : Ideal.absNorm I ≠ 0 := fun h ↦ hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans_lt hN

theorem z_e_lt {I : Ideal (𝓞 K)} (hI : I ≠ 0) {N : ℕ} (hN : Ideal.absNorm I < N)
    (v : HeightOneSpectrum (𝓞 K)) : primeIdealExponent K I v < N :=
  (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (z_two_le K v) _)).trans
    (z_e_bound K hI hN v)

theorem z_e_mem {I : Ideal (𝓞 K)} (hI : I ≠ 0) {N : ℕ} (hN : Ideal.absNorm I < N)
    (v : HeightOneSpectrum (𝓞 K)) (h : primeIdealExponent K I v ≠ 0) : Ideal.absNorm v.asIdeal < N :=
  (Nat.le_self_pow h _).trans_lt (z_e_bound K hI hN v)

theorem finite_primes_absNorm_lt (N : ℕ) : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal < N}.Finite := by
  have := Set.Finite.preimage (f := fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal)
    (fun v _ w _ h ↦ HeightOneSpectrum.ext h) (z_fin K (Finset.range N))
  simpa [Set.preimage, Finset.mem_range] using this

def z_ps (N : ℕ) : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_absNorm_lt K N).toFinset

theorem z_mem_ps {N : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ z_ps K N ↔ Ideal.absNorm v.asIdeal < N := by
  simp [z_ps]

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
