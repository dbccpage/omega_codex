import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.InvariantDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness MvPowerSeries Finset

noncomputable section

theorem coeff_substX {K : Type*} [CommRing K] {n : ℕ} (i : Fin n)
    (g : MvPowerSeries (Fin 1) K) (e : Fin n →₀ ℕ) :
    coeff e (subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin n) K)) g) =
      if e = Finsupp.single i (e i) then coeff (Finsupp.single 0 (e i)) g else 0 := by
  classical
  have ha : HasSubst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin n) K)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X i)
  rw [coeff_subst ha]
  have hprod : ∀ d : Fin 1 →₀ ℕ,
      (d.prod fun _ k => (X i : MvPowerSeries (Fin n) K) ^ k) = X i ^ (d 0) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one]
  simp_rw [hprod, X_pow_eq, coeff_monomial]
  split_ifs with he
  · rw [finsum_eq_single _ (Finsupp.single 0 (e i))]
    · simp [← he]
    · intro d hd
      rw [if_neg, smul_zero]
      intro h
      apply hd
      apply Finsupp.ext
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      rw [Finsupp.single_eq_same]
      have := congrArg (fun K : Fin n →₀ ℕ => K i) h
      simpa using this.symm
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg, smul_zero]
    intro h
    apply he
    rw [h]
    simp

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem coeff_onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) (e : Fin S.g →₀ ℕ) :
    coeff e (onePlusVarPow S i c) =
      if e = Finsupp.single i (e i) then S.ι (Ring.choose c (e i)) else 0 := by
  rw [onePlusVarPow, coeff_substX, coeff_padicBinomialSeries, Finsupp.single_eq_same]

theorem mvHasseDeriv_onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) (I : Fin S.g →₀ ℕ) :
    mvHasseDerivCommRing I (onePlusVarPow S i c) =
      if I = Finsupp.single i (I i) then C (S.ι (Ring.choose c (I i))) * onePlusVarPow S i (c - (I i : ℕ))
      else 0 := by
  classical
  ext J
  rw [coeff_hs, coeff_onePlusVarPow]
  by_cases hI : I = Finsupp.single i (I i)
  · rw [if_pos hI, coeff_C_mul, coeff_onePlusVarPow]
    have hiff : J + I = Finsupp.single i ((J + I) i) ↔ J = Finsupp.single i (J i) := by
      constructor
      · intro hJI
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · have h1 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hJI
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk] at h1
          rw [Finsupp.single_eq_of_ne hk]
          omega
      · intro hJ
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · have h1 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hJ
          have h2 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hI
          simp only [Finsupp.single_eq_of_ne hk] at h1 h2
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk]
          omega
    by_cases hJ : J = Finsupp.single i (J i)
    · rw [if_pos (hiff.mpr hJ), if_pos hJ]
      have hprod : (∏ k, (((J k + I k).choose (I k) : ℕ) : Cp)) =
          (((J i + I i).choose (I i) : ℕ) : Cp) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [Finset.prod_eq_one, mul_one]
        intro k hk
        have hk' := Finset.ne_of_mem_erase hk
        have h2 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hI
        simp only [Finsupp.single_eq_of_ne hk'] at h2
        rw [h2]
        simp
      rw [hprod, Finsupp.add_apply]
      have hc := Ring.choose_smul_choose c (Nat.le_add_left (I i) (J i))
      rw [Nat.add_sub_cancel] at hc
      have := congrArg S.ι hc
      rw [nsmul_eq_mul, map_mul, map_natCast, map_mul] at this
      rw [this]
    · rw [if_neg (fun h => hJ (hiff.mp h)), if_neg hJ, mul_zero, mul_zero]
  · rw [if_neg hI, if_neg, mul_zero, map_zero]
    intro hJI
    apply hI
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · have h1 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hJI
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk] at h1
      rw [Finsupp.single_eq_of_ne hk]
      omega

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
