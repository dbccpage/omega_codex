import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem seriesToGroupAlgebraModPow_mul {h ν N : ℕ} (f g : padicIntMvPowerSeries p h) :
    seriesToGroupAlgebraModPow (p := p) h ν N (f * g) = seriesToGroupAlgebraModPow h ν N f * seriesToGroupAlgebraModPow h ν N g := by
  classical
  set T := exponentBoxLt h (p ^ ν * N) with hT
  set F : (Fin h →₀ ℕ) × (Fin h →₀ ℕ) → AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν) :=
    fun x => (PadicInt.toZModPow N (coeff x.1 f) * PadicInt.toZModPow N (coeff x.2 g)) •
      reducedAugMonomial h ν N (x.1 + x.2) with hF
  have hR : seriesToGroupAlgebraModPow (p := p) h ν N f * seriesToGroupAlgebraModPow h ν N g = ∑ x ∈ T ×ˢ T, F x := by
    unfold seriesToGroupAlgebraModPow
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun L' _ => ?_
    rw [hF]
    simp only
    rw [smul_mul_smul_comm, ← reducedAugMonomial_add]
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin h →₀ ℕ)) Finset.HasAntidiagonal.antidiagonal := by
    intro M _ M' _ hne
    refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
    rw [← hx, ← hx']
  have hL : seriesToGroupAlgebraModPow (p := p) h ν N (f * g) = ∑ x ∈ T.biUnion Finset.HasAntidiagonal.antidiagonal, F x := by
    unfold seriesToGroupAlgebraModPow
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [coeff_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hF]
    simp only
    rw [map_mul, hx]
  have hset : T.biUnion Finset.HasAntidiagonal.antidiagonal = (T ×ˢ T).filter (fun x => x.1 + x.2 ∈ T) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨⟨exponentBoxLt_mem.mpr fun i => ?_, exponentBoxLt_mem.mpr fun i => ?_⟩, hM⟩
      · have := exponentBoxLt_mem.mp hM i
        rw [Finsupp.add_apply] at this; omega
      · have := exponentBoxLt_mem.mp hM i
        rw [Finsupp.add_apply] at this; omega
    · rintro ⟨-, hx⟩
      exact ⟨_, hx, rfl⟩
  rw [hL, hR, hset, Finset.sum_filter_of_ne]
  intro x _ hx
  by_contra hnot
  apply hx
  obtain ⟨i, hi⟩ : ∃ i, p ^ ν * N ≤ (x.1 + x.2) i := by
    by_contra hc
    push Not at hc
    exact hnot (exponentBoxLt_mem.mpr hc)
  rw [hF]
  simp only
  rw [reducedAugMonomial_big _ ⟨i, hi⟩, smul_zero]

def seriesToGroupAlgebraModPowHom (h ν N : ℕ) (hN : 1 ≤ N) :
    padicIntMvPowerSeries p h →+* AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν) where
  toFun := seriesToGroupAlgebraModPow h ν N
  map_one' := seriesToGroupAlgebraModPow_one hN
  map_mul' := seriesToGroupAlgebraModPow_mul
  map_zero' := by unfold seriesToGroupAlgebraModPow; simp
  map_add' := seriesToGroupAlgebraModPow_add

theorem seriesToGroupAlgebraModPowHom_apply {h ν N : ℕ} (hN : 1 ≤ N) (f : padicIntMvPowerSeries p h) :
    seriesToGroupAlgebraModPowHom (p := p) h ν N hN f = seriesToGroupAlgebraModPow h ν N f := rfl

theorem reduceCoeffModPow_single {h ν N : ℕ} (m : LatticeModPrimePow p h ν) (r : ℤ_[p]) :
    reduceCoeffModPow h ν N (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (PadicInt.toZModPow N r) := by
  simp [reduceCoeffModPow]

theorem reducedAugMonomial_single {h ν N : ℕ} (j : Fin h) :
    reducedAugMonomial (p := p) h ν N (Finsupp.single j 1) = reduceCoeffModPow h ν N (basisElementSubOne p ν j) := by
  classical
  unfold reducedAugMonomial
  congr 1
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi, pow_zero])
    (fun h' => absurd (Finset.mem_univ j) h'), Finsupp.single_eq_same, pow_one]

theorem seriesToGroupAlgebraModPow_X {h ν N : ℕ} (j : Fin h) :
    seriesToGroupAlgebraModPow (p := p) h ν N (X j) = reduceCoeffModPow h ν N (basisElementSubOne p ν j) := by
  classical
  unfold seriesToGroupAlgebraModPow
  by_cases hT : Finsupp.single j 1 ∈ exponentBoxLt h (p ^ ν * N)
  · rw [Finset.sum_eq_single (Finsupp.single j 1)
      (fun L _ hL => by rw [coeff_X, if_neg hL, map_zero, zero_smul]) (fun h' => absurd hT h'),
      coeff_X, if_pos rfl, map_one, one_smul, reducedAugMonomial_single]
  · rw [Finset.sum_eq_zero (fun L hL => by
      rw [coeff_X, if_neg (fun e : L = Finsupp.single j 1 => hT (e ▸ hL)), map_zero, zero_smul])]
    obtain ⟨i, hi⟩ : ∃ i, p ^ ν * N ≤ (Finsupp.single j 1 : Fin h →₀ ℕ) i := by
      by_contra hc
      push Not at hc
      exact hT (exponentBoxLt_mem.mpr hc)
    rw [← reducedAugMonomial_single, reducedAugMonomial_big _ ⟨i, hi⟩]

theorem toZModPow_eq_zero_of_norm_le {N : ℕ} (x : ℤ_[p]) (hx : ‖x‖ ≤ (p : ℝ) ^ (-(N : ℤ))) :
    PadicInt.toZModPow N x = 0 := by
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow x N).mp hx
  rw [← PadicInt.ker_toZModPow] at h1
  exact h1

theorem seriesToGroupAlgebraModPow_S {h ν N E : ℕ} (hE : h * (p ^ ν * N) + N ≤ E) {s : padicIntMvPowerSeries p h}
    (hs : s ∈ AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.smallSeriesIdeal p E 0) : seriesToGroupAlgebraModPow (p := p) h ν N s = 0 := by
  unfold seriesToGroupAlgebraModPow
  refine Finset.sum_eq_zero fun L hL => ?_
  have hb := ((AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.smallSeriesIdeal_mem.mp hs) L).2
  have hdeg : L.degree ≤ h * (p ^ ν * N) := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, L i ≤ ∑ _i : Fin h, p ^ ν * N :=
          Finset.sum_le_sum fun i _ => (exponentBoxLt_mem.mp hL i).le
      _ = h * (p ^ ν * N) := by simp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hc : ‖coeff L s‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    refine hb.trans (zpow_le_zpow_right₀ hp1 ?_)
    have : (L.degree : ℤ) ≤ (h * (p ^ ν * N) : ℕ) := by exact_mod_cast hdeg
    push_cast at this ⊢
    omega
  rw [toZModPow_eq_zero_of_norm_le _ hc, zero_smul]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
