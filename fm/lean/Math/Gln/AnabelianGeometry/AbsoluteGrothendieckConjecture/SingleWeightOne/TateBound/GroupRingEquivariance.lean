import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingHomomorphism

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem seriesToGroupAlgebraModPow_padicBinomialPow {h ν N : ℕ} (hN : 1 ≤ N) (j : Fin h) (a : ℤ_[p]) :
    seriesToGroupAlgebraModPow (p := p) h ν N (onePlusXPadicPow p j a) =
      AddMonoidAlgebra.single (Pi.single j (PadicInt.toZModPow ν a) : LatticeModPrimePow p h ν) 1 := by
  set E := h * (p ^ ν * N) + N + ν with hE
  set n : ℕ := (PadicInt.toZModPow E a).val with hn
  obtain ⟨b, hab⟩ : ∃ b : ℤ_[p], a = n + (p : ℤ_[p]) ^ E * b := by
    have hk : a - n ∈ RingHom.ker (PadicInt.toZModPow E : ℤ_[p] →+* ZMod (p ^ E)) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
    obtain ⟨b, hb⟩ := hk
    exact ⟨b, by rw [mul_comm, hb]; ring⟩
  set φ := seriesToGroupAlgebraModPowHom (p := p) h ν N hN with hφ
  have h1 : φ (onePlusXPadicPow p j ((p : ℤ_[p]) ^ E * b)) = 1 := by
    have hs := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_sub_one_mem_smallSeriesIdeal (p := p) j E b
    have h0 : φ (onePlusXPadicPow p j ((p : ℤ_[p]) ^ E * b) - 1) = 0 := by
      rw [hφ, seriesToGroupAlgebraModPowHom_apply]
      exact seriesToGroupAlgebraModPow_S (E := E + 1) (by omega) hs
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hz : (1 : padicIntMvPowerSeries p h) + X j = X j + 1 := add_comm _ _
  have h2 : φ (onePlusXPadicPow p j (n : ℤ_[p])) =
      AddMonoidAlgebra.single (Pi.single j (n : ZMod (p ^ ν)) : LatticeModPrimePow p h ν) 1 := by
    rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_natCast, map_pow, map_add, map_one, hφ, seriesToGroupAlgebraModPowHom_apply, seriesToGroupAlgebraModPow_X,
      ← map_one (reduceCoeffModPow (p := p) h ν N), ← map_add, basisElementSubOne, add_sub_cancel,
      ← map_pow, projToFiniteQuotientFun_zpow, reduceCoeffModPow_single, map_one]
  have hν : PadicInt.toZModPow ν a = (n : ZMod (p ^ ν)) := by
    rw [hab, map_add, map_natCast, map_mul, map_pow, map_natCast,
      projToFiniteQuotientFun_p_pow_zero (N := ν) (s := E) (by omega), zero_mul, add_zero]
  rw [hν, ← seriesToGroupAlgebraModPowHom_apply hN, hab, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_add_eq_mul, map_mul, ← hφ, h1, mul_one, h2]

def matrixActZModAddHom {h : ℕ} (ν : ℕ) (A : Matrix (Fin h) (Fin h) ℤ_[p]) :
    LatticeModPrimePow p h ν →+ LatticeModPrimePow p h ν where
  toFun := matrixActZMod p ν A
  map_zero' := by funext j; simp [matrixActZMod]
  map_add' x y := by funext j; simp [matrixActZMod, add_mul, Finset.sum_add_distrib]

theorem matrixActZMod_single {h ν : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[p]) (k : Fin h) :
    matrixActZMod p ν A (Pi.single k 1) = fun j => PadicInt.toZModPow ν (A k j) := by
  classical
  funext j
  simp [matrixActZMod, Pi.single_apply]

theorem seriesToGroupAlgebraModPow_PzA {h ν N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (k : Fin h) :
    seriesToGroupAlgebraModPowHom (p := p) h ν N hN (matrixBinomialSubst p A k) =
      AddMonoidAlgebra.mapDomainRingHom (ZMod (p ^ N)) (matrixActZModAddHom (p := p) ν A)
        (reduceCoeffModPow h ν N (basisElementSubOne p ν k)) := by
  classical
  unfold matrixBinomialSubst
  rw [map_sub, map_one, map_prod]
  simp only [seriesToGroupAlgebraModPowHom_apply, seriesToGroupAlgebraModPow_padicBinomialPow hN]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, basisElementSubOne, map_sub, map_one,
    reduceCoeffModPow_single, map_sub, map_one, map_one]
  congr 1
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  congr 1
  show ∑ j, (Pi.single j (PadicInt.toZModPow ν (A k j)) : LatticeModPrimePow p h ν) =
    matrixActZMod p ν A (Pi.single k 1)
  rw [matrixActZMod_single, Finset.univ_sum_single]

theorem mapDomain_coeff {h ν N : ℕ} (f : LatticeModPrimePow p h ν → LatticeModPrimePow p h ν)
    (y : AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν)) (b : LatticeModPrimePow p h ν) :
    (AddMonoidAlgebra.mapDomain f y).coeff b =
      ∑ b' : LatticeModPrimePow p h ν, if f b' = b then y.coeff b' else 0 := by
  classical
  show (Finsupp.mapDomain f y.coeff) b = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun i => by simp)]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finsupp.single_apply]

theorem augmentationMonomialCoeff_small {h ν N : ℕ} (L : Fin h →₀ ℕ) (b : LatticeModPrimePow p h ν)
    (hL : ∃ i, p ^ ν * N ≤ L i) : ‖augmentationMonomialCoeff p ν L b‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨i, hi⟩ := hL
  obtain ⟨c, hc⟩ := augmentationMonomialCoeff_eq (p := p) (ν := ν) L b
  have hs : N ≤ ∑ j, L j / p ^ ν := by
    have h1 : N ≤ L i / p ^ ν := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _)]
      rw [mul_comm]; exact hi
    exact h1.trans (Finset.single_le_sum (f := fun j => L j / p ^ ν) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
  refine (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)).trans ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1) hs

theorem augmentationCoeffEquivariance_holds : augmentationCoeffEquivariance p := by
  intro h ν A M b
  classical
  set F := ∏ k, matrixBinomialSubst p A k ^ M k with hFdef
  set t : (Fin h →₀ ℕ) → ℤ_[p] := fun L => coeff L F * augmentationMonomialCoeff p ν L b with htdef
  set V := ∑ b' : LatticeModPrimePow p h ν, if matrixActZMod p ν A b' = b then augmentationMonomialCoeff p ν M b' else 0
    with hV
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have ht_le : ∀ L, ‖t L‖ ≤ ‖augmentationMonomialCoeff p ν L b‖ := fun L => by
    rw [htdef, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  have ht0 : Tendsto t cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    rw [eventually_cofinite]
    refine (exponentBoxLt h (p ^ ν * N)).finite_toSet.subset fun L hL => ?_
    simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hL
    by_contra hLT
    obtain ⟨i, hi⟩ : ∃ i, p ^ ν * N ≤ L i := by
      by_contra hc
      push Not at hc
      exact hLT (exponentBoxLt_mem.mpr hc)
    have := (ht_le L).trans (augmentationMonomialCoeff_small L b ⟨i, hi⟩)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at this
    linarith
  have hsum : Summable t := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ht0
  suffices htsum : ∑' L, t L = V by rw [← htsum]; exact hsum.hasSum
  refine PadicInt.ext_of_toZModPow.mp fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  set T := exponentBoxLt h (p ^ ν * N) with hT
  have hsplit := (hsum.sum_add_tsum_compl (s := T)).symm
  have htail : PadicInt.toZModPow N (∑' L : ↑((T : Set (Fin h →₀ ℕ))ᶜ), t L) = 0 := by
    refine toZModPow_eq_zero_of_norm_le _ (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (by positivity) fun L => ?_)
    refine (ht_le L).trans (augmentationMonomialCoeff_small _ b ?_)
    by_contra hc
    push Not at hc
    exact L.2 (exponentBoxLt_mem.mpr hc)
  rw [hsplit, map_add, htail, add_zero, map_sum]
  have hcoef : (seriesToGroupAlgebraModPow (p := p) h ν N F).coeff b =
      ∑ L ∈ T, PadicInt.toZModPow N (t L) := by
    unfold seriesToGroupAlgebraModPow
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, htdef, map_mul, smul_eq_mul]
    congr 1
  rw [← hcoef, ← seriesToGroupAlgebraModPowHom_apply (hN := hN), hFdef, map_prod]
  simp only [map_pow, seriesToGroupAlgebraModPow_PzA hN]
  set D := AddMonoidAlgebra.mapDomainRingHom (ZMod (p ^ N)) (matrixActZModAddHom (p := p) ν A) with hD
  have e : ∏ k, (D (reduceCoeffModPow h ν N (basisElementSubOne p ν k))) ^ M k =
      D (reduceCoeffModPow h ν N (∏ k, basisElementSubOne p ν k ^ M k)) := by
    rw [map_prod, map_prod]
    simp only [map_pow]
  rw [e, hD, AddMonoidAlgebra.mapDomainRingHom_apply, mapDomain_coeff, hV, map_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have hact : (matrixActZModAddHom (p := p) ν A) b' = matrixActZMod p ν A b' := rfl
  rw [hact]
  split_ifs with hb'
  · unfold reduceCoeffModPow augmentationMonomialCoeff
    rw [AddMonoidAlgebra.coeff_mapRingHom]
  · rw [map_zero]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
