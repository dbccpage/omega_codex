import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.EpsilonBoundKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Main

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.LeafBundles.LeafBundleExample
variable {p : ℕ} [hp : Fact p.Prime]

theorem latticeTateCondition_rankOneBase_of_dualFamily_atEveryPrime (T2 : unramifiedDiscreteProps p) (hp3 : 2 ≤ p)
    (hconj : AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p) (hax : AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p)
    (hon : AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p) (hTow : AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots p)
    (hTBk : AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBoundAtEveryPrime p) (hOpen : openSubgroupContainsFixer p) (hDual : independenceOfCharactersDualFamily p) :
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  refine latticeTateCondition_rankOneBase_of_openSubgroups T2 fun U hU => ?_
  obtain ⟨M, hfd, hMst, hMU⟩ := hOpen U hU
  have : Module.Free (completedMaxUnramified p) M := Module.Free.of_divisionRing _ _
  set b := Module.finBasis (completedMaxUnramified p) M with hb
  obtain ⟨n1, hn1⟩ := basisImageVectorSet_stab b
  have hfin : (basisImageVectorSet b n1).Finite := (basisImageVectorSet_finite b).subset (basisImageVectorSet_anti b (Nat.zero_le n1))
  set N := hfin.toFinset with hNdef
  have hN : (N : Set _) = basisImageVectorSet b n1 := hfin.coe_toFinset
  have memN : ∀ v, v ∈ N ↔ v ∈ basisImageVectorSet b n1 := fun v => by rw [← Finset.mem_coe, hN]
  have h1 : ‖(inertiaCyclotomicChar p (1 : padicInertiaSubgroup p) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n1 : ℤ)) := by
    rw [map_one, Units.val_one, sub_self, norm_zero]; positivity
  obtain ⟨l, hl⟩ := hDual M _ b N
    (fun v hv => by
      obtain ⟨σ, -, hσ⟩ := (memN v).1 hv
      exact ⟨σ, fun i => (congrFun hσ i).symm⟩)
    (basisImageVector b 1) ((memN _).2 ⟨1, h1, rfl⟩)
  set C := ∑ i, ‖l i‖ * ‖((b i : M) : ℂ_[p])‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨(n1 : ℝ) + 7 + Real.logb p (C + 1), fun ν o ε hε => ?_⟩
  have hkey : ∀ ε' : ℝ, 0 < ε' → ε ≤ ε' →
      ‖o‖ ≤ (C + 1) * (p : ℝ) ^ (ν + n1 + 7) * ε' := fun ε' hε' hεε' =>
    rankOne_epsilon_bound_key_atEveryPrime hconj hax hon hTow hTBk hp3 M hMst b hn1 N hN l hl U (fun σ hσ => hMU σ hσ) ν o ε'
      hε' fun σ hσ hσν => (hε σ hσ hσν).trans hεε'
  have hK : (C + 1) * (p : ℝ) ^ (ν + n1 + 7) ≤ (p : ℝ) ^ ((ν : ℝ) + ((n1 : ℝ) + 7 + Real.logb p (C + 1))) := by
    have e : (p : ℝ) ^ ((ν : ℝ) + ((n1 : ℝ) + 7 + Real.logb p (C + 1))) =
        (p : ℝ) ^ (ν + n1 + 7) * (C + 1) := by
      rw [show (ν : ℝ) + ((n1 : ℝ) + 7 + Real.logb p (C + 1)) =
          ((ν + n1 + 7 : ℕ) : ℝ) + Real.logb p (C + 1) by push_cast; ring,
        Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp1.ne' hC1]
    exact ((mul_comm _ _).trans e.symm).le
  have hKpos : 0 < (C + 1) * (p : ℝ) ^ (ν + n1 + 7) := mul_pos hC1 (pow_pos hp0 _)
  have hε0 : 0 ≤ ε := by
    have h := hε 1 U.one_mem (by rw [map_one, Units.val_one, sub_self, norm_zero]; positivity)
    rw [map_one, Units.val_one, PadicInt.coe_one, map_one, one_mul, inertia_one_smul₂, sub_self,
      norm_zero] at h
    exact h
  rcases hε0.lt_or_eq with hpos | hzero
  · exact (hkey ε hpos le_rfl).trans (mul_le_mul_of_nonneg_right hK hpos.le)
  · have ho : ‖o‖ = 0 := by
      by_contra hne
      have hopos : 0 < ‖o‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set K := (C + 1) * (p : ℝ) ^ (ν + n1 + 7)
      have h2 := hkey (‖o‖ / (2 * K)) (div_pos hopos (by positivity)) (by rw [← hzero]; positivity)
      have h3 : K * (‖o‖ / (2 * K)) = ‖o‖ / 2 := by field_simp
      linarith
    rw [ho, ← hzero, mul_zero]

theorem tateBoundRankOneLattice_holds_atEveryPrime : tateBoundRankOneLatticeAtEveryPrime p := fun T2 hp3 hconj hax hon hTow hTBk =>
  latticeTateCondition_rankOneBase_of_dualFamily_atEveryPrime T2 hp3 hconj hax hon hTow hTBk (AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p)
    (AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.characterDualFamily_holds p)

theorem latticeTateCondition_rankOneBase_atEveryPrime (T2 : unramifiedDiscreteProps p) (hp3 : 2 ≤ p) :
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) :=
  tateBoundRankOneLattice_holds_atEveryPrime T2 hp3 (AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p) (AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots_holds p)
    (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p) (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots_holds p) (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBound_holds_atEveryPrime p)

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
