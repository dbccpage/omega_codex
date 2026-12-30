import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.MinimalPolynomialBound

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

theorem eulerBoundIntegrallyClosed_thm : eulerBoundIntegrallyClosed := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ x F hF hFx hx z hz
  have hAx : IsIntegral A x := ⟨F, hF, by simpa [aeval_def] using hFx⟩
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  obtain ⟨G, hG⟩ := minpoly.isIntegrallyClosed_dvd hAx hFx
  have hmK : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  set O : Subring K := (algebraMap A K).range
  have hmem : ∀ (q : A[X]) i, (q.map (algebraMap A K)).coeff i ∈ O := fun q i => by
    rw [coeff_map]; exact ⟨_, rfl⟩
  have hmin : ∀ i, (minpoly K x).coeff i ∈ O := fun i => by rw [hmK]; exact hmem _ i
  have hFG : F.map (algebraMap A K) = minpoly K x * G.map (algebraMap A K) := by
    rw [hG, Polynomial.map_mul, hmK]
  have htr : ∀ i : ℕ, Algebra.trace K L (z * x ^ i) ∈ O := fun i =>
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hz.mul (hAx.pow i)))
  have hc := derivative_multiple_mul_mem_polynomialAdjoinSubring O x hx hmin _ _ hFG (hmem G) z htr
  rw [derivative_map, aeval_map_algebraMap] at hc
  obtain ⟨p, hp, hpe⟩ := (mem_polynomialAdjoinSubring_iff O x _).1 hc
  obtain ⟨q, hq⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 hp)
  refine ⟨q, ?_⟩
  rw [← hpe, ← hq, aeval_map_algebraMap]

section Normed

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

variable (K) in
def baseValuationSubring : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_baseValuationSubring_iff {a : K} : a ∈ baseValuationSubring K ↔ ‖a‖ ≤ 1 := Iff.rfl

theorem snorm_mul (a b : L) :
    spectralNorm K L (a * b) = spectralNorm K L a * spectralNorm K L b :=
  spectralAlgNorm_mul a b

variable (K L) in
def spectralValuationSubring : Subring L where
  carrier := {y | spectralNorm K L y ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, snorm_mul] at *
    nlinarith [spectralNorm_nonneg (K := K) a, spectralNorm_nonneg (K := K) b]
  one_mem' := by simp [spectralNorm_one]
  add_mem' {a b} ha hb :=
    (isNonarchimedean_spectralNorm (K := K) (L := L) a b).trans (max_le ha hb)
  zero_mem' := by simp [spectralNorm_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)]; exact ha

theorem mem_spectralValuationSubring_iff {y : L} : y ∈ spectralValuationSubring K L ↔ spectralNorm K L y ≤ 1 := Iff.rfl

theorem mem_spectralValuationSubring_of_mem_adjoin (x : L) (hx : spectralNorm K L x ≤ 1) {y : L}
    (hy : y ∈ polynomialAdjoinSubring (baseValuationSubring K) x) : y ∈ spectralValuationSubring K L := by
  obtain ⟨p, hp, rfl⟩ := (mem_polynomialAdjoinSubring_iff _ x y).1 hy
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  refine mul_mem ?_ (pow_mem hx _)
  rw [mem_spectralValuationSubring_iff, spectralNorm_extends]; exact hp i

theorem norm_trace_le_one_of_spectralNorm_le {w : L} (hw : spectralNorm K L w ≤ 1) : ‖Algebra.trace K L w‖ ≤ 1 := by
  have hm : ∀ n, ‖(minpoly K w).coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral w))).1 hw
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, norm_mul, norm_neg]
  have h1 : ‖((Module.finrank (IntermediateField.adjoin K {w}) L : ℕ) : K)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one K _
  have h2 : ‖(minpoly K w).nextCoeff‖ ≤ 1 := by
    rw [nextCoeff]; split_ifs
    · simp
    · exact hm _
  nlinarith [norm_nonneg ((Module.finrank (IntermediateField.adjoin K {w}) L : ℕ) : K),
    norm_nonneg (minpoly K w).nextCoeff]

theorem euler_mem (x : L) (F : K[X]) (hF : F.Monic) (hFc : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hFx : aeval x F = 0) (hx : Algebra.adjoin K {x} = ⊤) :
    spectralNorm K L x ≤ 1 ∧ ∀ z : L, spectralNorm K L z ≤ 1 →
      aeval x (derivative F) * z ∈ polynomialAdjoinSubring (baseValuationSubring K) x := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨hmc, G, _, hGc, hFG⟩ := gaussLemmaMonicFactor_thm K F (minpoly K x) hF (minpoly.monic hint) hFc
    (minpoly.dvd K x hFx)
  have hx1 : spectralNorm K L x ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hint)).2 hmc
  refine ⟨hx1, fun z hz => ?_⟩
  refine derivative_multiple_mul_mem_polynomialAdjoinSubring (baseValuationSubring K) x hx hmc F G hFG hGc z (fun i => ?_)
  exact norm_trace_le_one_of_spectralNorm_le (mul_mem (show z ∈ spectralValuationSubring K L from hz) (pow_mem (show x ∈ spectralValuationSubring K L from hx1) i))

end Normed

theorem eulerBoundSpectralNorm_thm : eulerBoundSpectralNorm := by
  intro K L _ _ _ _ _ _ x F hF hFc hFx hx z hz
  obtain ⟨p, hp, hpe⟩ := (mem_polynomialAdjoinSubring_iff _ x _).1 ((euler_mem x F hF hFc hFx hx).2 z hz)
  exact ⟨p, hp, hpe.symm⟩

end

end AbsoluteGrothendieck.GaussFields.H0
