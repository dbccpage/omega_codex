import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingStatement

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem projToFiniteQuotientFun_zpow {h ν : ℕ} (i : Fin h) (n : ℕ) :
    (AddMonoidAlgebra.single (Pi.single i 1 : LatticeModPrimePow p h ν) (1 : ℤ_[p])) ^ n =
      AddMonoidAlgebra.single (Pi.single i (n : ZMod (p ^ ν)) : LatticeModPrimePow p h ν) 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem exists_basisElementSubOne_pow_eq_p_mul {h ν : ℕ} (i : Fin h) :
    ∃ u : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν),
      basisElementSubOne p ν i ^ (p ^ ν) = (p : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν)) * u := by
  set z : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν) := AddMonoidAlgebra.single (Pi.single i 1) 1
    with hz
  have hW : basisElementSubOne p ν i = z + (-1) := by rw [basisElementSubOne, sub_eq_add_neg]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out z (-1) ν
  have hzq : z ^ (p ^ ν) = 1 := by
    rw [hz, projToFiniteQuotientFun_zpow]
    have : ((p ^ ν : ℕ) : ZMod (p ^ ν)) = 0 := ZMod.natCast_self _
    rw [this, Pi.single_zero, AddMonoidAlgebra.one_def]
  rw [hW, hr, hzq]
  rcases Nat.even_or_odd (p ^ ν) with he | ho
  · have h2 : p = 2 := (Nat.Prime.even_iff hp.out).mp (Nat.even_pow.mp he).1
    have hp2 : (p : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν)) = 1 + 1 := by
      have := congrArg (fun n : ℕ => (n : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν)))
        (show p = 1 + 1 by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using this
    rw [he.neg_one_pow]
    refine ⟨1 - z * r, ?_⟩
    rw [hp2]; ring
  · rw [ho.neg_one_pow]
    exact ⟨-(z * r), by ring⟩

theorem exists_basisElementSubOne_pow_eq_prime_pow_mul {h ν : ℕ} (i : Fin h) (m : ℕ) :
    ∃ y : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν),
      basisElementSubOne p ν i ^ m = (p : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν)) ^ (m / p ^ ν) * y := by
  obtain ⟨u, hu⟩ := exists_basisElementSubOne_pow_eq_p_mul (p := p) (ν := ν) i
  refine ⟨u ^ (m / p ^ ν) * basisElementSubOne p ν i ^ (m % p ^ ν), ?_⟩
  conv_lhs => rw [← Nat.div_add_mod m (p ^ ν), pow_add, pow_mul, hu, mul_pow]
  ring

theorem exists_prod_basisElementSubOne_pow_eq_prime_pow_mul {h ν : ℕ} (L : Fin h →₀ ℕ) :
    ∃ y : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν),
      ∏ i, basisElementSubOne p ν i ^ L i =
        (p : AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν)) ^ (∑ i, L i / p ^ ν) * y := by
  have H := fun i => exists_basisElementSubOne_pow_eq_prime_pow_mul (p := p) (ν := ν) i (L i)
  choose y hy using H
  refine ⟨∏ i, y i, ?_⟩
  rw [Finset.prod_congr rfl (fun i _ => hy i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem augmentationMonomialCoeff_eq {h ν : ℕ} (L : Fin h →₀ ℕ) (b : LatticeModPrimePow p h ν) :
    ∃ c : ℤ_[p], augmentationMonomialCoeff p ν L b = (p : ℤ_[p]) ^ (∑ i, L i / p ^ ν) * c := by
  obtain ⟨y, hy⟩ := exists_prod_basisElementSubOne_pow_eq_prime_pow_mul (p := p) (ν := ν) L
  refine ⟨y.coeff b, ?_⟩
  unfold augmentationMonomialCoeff
  rw [hy, ← Nat.cast_pow, ← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  push_cast
  rfl

theorem augmentationCoeffBound_holds : augmentationCoeffBound p := by
  intro h ν L b
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨c, hc⟩ := augmentationMonomialCoeff_eq (p := p) (ν := ν) L b
  set s := ∑ i, L i / p ^ ν with hs
  rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
  have hc1 := PadicInt.norm_le_one c
  refine (mul_le_of_le_one_right (by positivity) hc1).trans ?_
  have hq : (0 : ℝ) < (p : ℝ) ^ ν := by positivity
  have hkey : (L.degree : ℝ) / (p : ℝ) ^ ν - h ≤ s := by
    rw [Finsupp.degree_eq_sum, hs]
    push_cast
    rw [Finset.sum_div]
    have : ((h : ℕ) : ℝ) = ∑ _i : Fin h, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hlt : L i < p ^ ν * (L i / p ^ ν + 1) := Nat.lt_mul_div_succ _ (pow_pos hp.out.pos _)
    have hlt' : (L i : ℝ) < (p : ℝ) ^ ν * (((L i / p ^ ν : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hq]
    linarith
  have e1 : ((p : ℝ)⁻¹) ^ s = (p : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
  have e2 : (p : ℝ) ^ h * ((p : ℝ) ^ (-(1 / (p : ℝ) ^ ν))) ^ L.degree =
      (p : ℝ) ^ ((h : ℝ) - (L.degree : ℝ) / (p : ℝ) ^ ν) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / (p : ℝ) ^ ν))), ← Real.rpow_mul hp0.le,
      ← Real.rpow_natCast (p : ℝ) h, ← Real.rpow_add hp0]
    congr 1
    ring
  rw [e1, e2]
  exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
