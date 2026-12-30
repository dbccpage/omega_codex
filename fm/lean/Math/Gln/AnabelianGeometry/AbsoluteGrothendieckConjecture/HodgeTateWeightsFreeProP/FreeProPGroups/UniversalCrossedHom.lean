import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FiniteQuotientGroups

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}

def abelianizationModPow (hg : IsFreeProPBasis p V d g) (k : ℕ) (v : V) : Fin d → ZMod (p ^ k) :=
  Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) (freeBasisToSemidirect hg k v).right

def truncatedFoxDerivative (hg : IsFreeProPBasis p V d g) (k : ℕ) (v : V) : Fin d → truncatedSeriesRing p d k :=
  Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) (freeBasisToSemidirect hg k v).left

theorem abelianizationModPow_red (hg : IsFreeProPBasis p V d g) {k k' : ℕ} (h : k ≤ k') (v : V) (i : Fin d) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (abelianizationModPow hg k' v i) = abelianizationModPow hg k v i := by
  unfold abelianizationModPow; rw [← freeBasisToSemidirect_red hg h v]; rfl

theorem truncatedFoxDerivative_red (hg : IsFreeProPBasis p V d g) {k k' : ℕ} (h : k ≤ k') (v : V) (i : Fin d) :
    truncatedRingReduction h (truncatedFoxDerivative hg k' v i) = truncatedFoxDerivative hg k v i := by
  unfold truncatedFoxDerivative; rw [← freeBasisToSemidirect_red hg h v]; rfl

theorem abelianizationModPow_mul (hg : IsFreeProPBasis p V d g) (k : ℕ) (v w : V) :
    abelianizationModPow hg k (v * w) = abelianizationModPow hg k v + abelianizationModPow hg k w := by
  unfold abelianizationModPow; rw [map_mul]; rfl

theorem truncatedFoxDerivative_mul (hg : IsFreeProPBasis p V d g) (k : ℕ) (v w : V) :
    truncatedFoxDerivative hg k (v * w) =
      truncatedFoxDerivative hg k v + truncatedBinomialMonomial p d k (abelianizationModPow hg k v) • truncatedFoxDerivative hg k w := by
  unfold truncatedFoxDerivative abelianizationModPow; rw [map_mul]; rfl

theorem abelianizationModPow_gen (hg : IsFreeProPBasis p V d g) (k : ℕ) (i : Fin d) :
    abelianizationModPow hg k (g i) = Pi.single i 1 := by
  unfold abelianizationModPow; rw [freeBasisToSemidirect_gen]; rfl

theorem truncatedFoxDerivative_gen (hg : IsFreeProPBasis p V d g) (k : ℕ) (i : Fin d) :
    truncatedFoxDerivative hg k (g i) = Pi.single i 1 := by
  unfold truncatedFoxDerivative; rw [freeBasisToSemidirect_gen]; rfl

theorem abelianizationModPow_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) : IsLocallyConstant (abelianizationModPow hg k) :=
  (freeBasisToSemidirect_lc hg k).comp fun x => Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) x.right

theorem truncatedFoxDerivative_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) : IsLocallyConstant (truncatedFoxDerivative hg k) :=
  (freeBasisToSemidirect_lc hg k).comp fun x => Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) x.left

def padicAbelianization (hg : IsFreeProPBasis p V d g) (v : V) (i : Fin d) : ℤ_[p] :=
  (exists_padicInt_of_compatible p (fun k => abelianizationModPow hg k v i) fun _ _ h => abelianizationModPow_red hg h v i).choose

theorem padicAbelianization_spec (hg : IsFreeProPBasis p V d g) (k : ℕ) (v : V) (i : Fin d) :
    PadicInt.toZModPow k (padicAbelianization hg v i) = abelianizationModPow hg k v i :=
  (exists_padicInt_of_compatible p (fun k => abelianizationModPow hg k v i) fun _ _ h => abelianizationModPow_red hg h v i).choose_spec k

def padicFoxDerivative (hg : IsFreeProPBasis p V d g) (v : V) (i : Fin d) : padicIntMvPowerSeries p d :=
  (exists_series_of_compatible_maximalIdeal_pow_classes p (fun k => truncatedFoxDerivative hg k v i) fun k k' f h hf => by
    rw [← truncatedFoxDerivative_red hg h, ← hf, truncatedRingReduction_mk]).choose

theorem padicFoxDerivative_spec (hg : IsFreeProPBasis p V d g) (k : ℕ) (v : V) (i : Fin d) :
    Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg v i) = truncatedFoxDerivative hg k v i :=
  (exists_series_of_compatible_maximalIdeal_pow_classes p (fun k => truncatedFoxDerivative hg k v i) fun k k' f h hf => by
    rw [← truncatedFoxDerivative_red hg h, ← hf, truncatedRingReduction_mk]).choose_spec k

theorem padicAbelianization_mul (hg : IsFreeProPBasis p V d g) (v w : V) :
    padicAbelianization hg (v * w) = padicAbelianization hg v + padicAbelianization hg w := by
  funext i
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  rw [Pi.add_apply, map_add, padicAbelianization_spec, padicAbelianization_spec, padicAbelianization_spec, abelianizationModPow_mul, Pi.add_apply]

theorem padicAbelianization_one (hg : IsFreeProPBasis p V d g) : padicAbelianization hg 1 = 0 := by
  have h := padicAbelianization_mul hg 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem padicAbelianization_gen (hg : IsFreeProPBasis p V d g) (i : Fin d) : padicAbelianization hg (g i) = Pi.single i 1 := by
  funext j
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  rw [padicAbelianization_spec, abelianizationModPow_gen]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

def binomialAbelianization (hg : IsFreeProPBasis p V d g) : V →* padicIntMvPowerSeries p d where
  toFun v := ∏ j, onePlusXPadicPow p j (padicAbelianization hg v j)
  map_one' := by
    simp only [padicAbelianization_one, Pi.zero_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    have := binomialPower_natCast p j 0
    simpa using this
  map_mul' v w := by
    simp only [padicAbelianization_mul, Pi.add_apply, binomialPower_add, Finset.prod_mul_distrib]

theorem binomialAbelianization_apply (hg : IsFreeProPBasis p V d g) (v : V) :
    binomialAbelianization hg v = ∏ j, onePlusXPadicPow p j (padicAbelianization hg v j) := rfl

theorem binomialAbelianization_gen (hg : IsFreeProPBasis p V d g) (i : Fin d) : binomialAbelianization hg (g i) = 1 + X i := by
  rw [binomialAbelianization_apply, padicAbelianization_gen, Finset.prod_eq_single i]
  · have := binomialPower_natCast p i 1
    simpa using this
  · intro j _ hj
    have := binomialPower_natCast p j 0
    simpa [Pi.single_apply, hj] using this
  · simp

theorem binomialAbelianization_mk (hg : IsFreeProPBasis p V d g) (k : ℕ) (v : V) :
    Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (binomialAbelianization hg v) = truncatedBinomialMonomial p d k (abelianizationModPow hg k v) := by
  rw [binomialAbelianization_apply, map_prod, truncatedBinomialMonomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_pow, ← binomialPower_natCast, Ideal.Quotient.eq]
  apply binomialPower_sub_mem_pow_of_dvd_sub
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    padicAbelianization_spec, map_natCast, ZMod.natCast_zmod_val, sub_self]

theorem padicFoxDerivative_crossed (hg : IsFreeProPBasis p V d g) (v w : V) (i : Fin d) :
    padicFoxDerivative hg (v * w) i = padicFoxDerivative hg v i + binomialAbelianization hg v * padicFoxDerivative hg w i := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq, map_add, map_mul, padicFoxDerivative_spec, padicFoxDerivative_spec, padicFoxDerivative_spec, binomialAbelianization_mk,
    truncatedFoxDerivative_mul]
  rfl

theorem padicFoxDerivative_gen (hg : IsFreeProPBasis p V d g) (j : Fin d) : padicFoxDerivative hg (g j) = Pi.single j 1 := by
  funext i
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq, padicFoxDerivative_spec, truncatedFoxDerivative_gen]
  rcases eq_or_ne i j with rfl | hj
  · simp
  · simp [hj]

theorem padicFoxDerivative_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) (i : Fin d) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg v i) := by
  simp only [padicFoxDerivative_spec]
  exact (truncatedFoxDerivative_lc hg k).comp fun c => c i

theorem binomialAbelianization_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (binomialAbelianization hg v) := by
  simp only [binomialAbelianization_mk]
  exact (abelianizationModPow_lc hg k).comp (truncatedBinomialMonomial p d k)

theorem padicAbelianization_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) (i : Fin d) :
    IsLocallyConstant fun v => PadicInt.toZModPow k (padicAbelianization hg v i) := by
  simp only [padicAbelianization_spec]
  exact (abelianizationModPow_lc hg k).comp fun c => c i

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
