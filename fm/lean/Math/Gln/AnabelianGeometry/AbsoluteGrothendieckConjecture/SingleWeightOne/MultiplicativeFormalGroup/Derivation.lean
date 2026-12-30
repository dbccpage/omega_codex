import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.IntegralSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Assembly.InverseMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem multiplicativeFormalGroup_lemma5 {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing (Finsupp.single i 1) f = pderiv (R := R) i f := by
  classical
  ext J
  rw [coeff_hs, coeff_pderiv]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one]
  · simp only [Finsupp.single_eq_same, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_one]
    ring
  · intro k hk
    rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
    simp

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem multiplicativeFormalGroup_lemma1 (i : Fin S.g) (f : S.PS) :
    groupLawTaylorCoeff S (Finsupp.single i 1) f = (1 + X i) * pderiv (R := Cp) i f := by
  show invariantHasseDeriv _ f = _
  rw [invariantHasseDeriv, multiplicativeFormalGroup_lemma5]
  congr 1
  rw [onePlusXPow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one]
  · simp
  · intro k hk
    rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), pow_zero]

theorem multiplicativeFormalGroup_lemma4 (hcs : multLeafMaxCoeff S hgh ≠ 0)
    (hdseq : ∀ f, multLeafDerivation S hgh f = C (multLeafMaxCoeff S hgh) * vectorFieldDerivation (multLeafNormalizedCoeff S hgh) f) (f : S.PS) :
    multLeafDerivation S hgh f = ∑ i, C (S.c 0 (multLeafBasisVec S hgh i)) * ((1 + X i) * pderiv (R := Cp) i f) := by
  rw [hdseq, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multLeafNormalizedCoeff, powerSeriesPartialDeriv]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hcs, one_mul, mul_assoc]

theorem multiplicativeFormalGroup_lemma7 (hN : W4Norm S) {n : ℕ} {ι : Type*} (s : Finset ι) (y : ι → S.Ainf)
    (hy : ∀ i ∈ s, y i ∈ S.A n ⊤) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, S.snorm (y i) ≤ M) :
    S.snorm (∑ i ∈ s, y i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hq : S.qnorm 0 ≤ 0 := by
      have hrep : (0 : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateRepresentatives S 0 :=
        ⟨fun _ => by simpa using Subring.zero_mem _, map_zero _⟩
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_le_rep S hrep).trans
        (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.repNorm_le_of_forall_gauss_le S le_rfl fun a => ?_)
      simp [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂]
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans (hq.trans hM)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_add_le S
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (hy a (Finset.mem_insert_self a s)))
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n
        (Subring.sum_mem _ fun i hi => hy i (Finset.mem_insert_of_mem hi)))).trans (max_le ?_ ?_)
    · exact hb a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hy i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))

variable {S hgh}

def multiplicativeFormalGroupDef1 (Pk : restrictionIdentities S hgh) (hd : S.d = 0) (n : ℕ) : S.Ainf →+ S.PS where
  toFun := ainfExpMapScaled S hgh n
  map_zero' := ainfExpMapScaled_zero Pk hd n
  map_add' := (Pk hd n).1

theorem multiplicativeFormalGroup_lemma2 {g : ℕ} (i : Fin g) : multiIndexTotalDegree (Finsupp.single i 1) = 1 := by
  simp [multiIndexTotalDegree]

theorem multiplicativeFormalGroup_lemma6 (hN : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (c : Cp) : S.snorm (S.mono 0 (C c)) ≤ ‖c‖ := by
  rw [((AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hN ⊤ isClosed_univ le_top n hT).2.1 (C c)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S c)]
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂ S c 1
  rw [mul_one] at h
  rw [h]
  exact mul_le_of_le_one_right (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_one_le S)

theorem multiplicativeFormalGroup_lemma3 (Pk : restrictionIdentities S hgh) (Pkinj : restrictionInjective S hgh) (Pds : invariantDerivationLaws S hgh)
    (PdAmem : derivationPreservesLevel S) (Ptau : levelTaylorMapsExist S hgh) : derivationLevelBound S hgh := by
  intro hd hN hsd c n0 hOK
  obtain ⟨tau, htmem, -, htbound, htk, -⟩ := Ptau hd hN hsd c n0 hOK
  obtain ⟨hcs, -, hdseq, -⟩ := Pds hd
  refine ⟨(∑ i, ‖S.c 0 (multLeafBasisVec S hgh i)‖) * (p : ℝ) ^ (1 / 2 : ℝ), fun n hn x hx => ?_⟩
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := hOK.2.2.2.trans (fun a ha => S.lat_mono hn ha)
  have hmem : ∀ i, S.mono 0 (C (S.c 0 (multLeafBasisVec S hgh i))) *
      coeff (Finsupp.single i 1) (tau n hn ⟨x, hx⟩) ∈ S.A n ⊤ := fun i =>
    Subring.mul_mem _ (monoC_mem S n _) (htmem n hn _ _)
  have key : ainfDerivation S n x = ∑ i, S.mono 0 (C (S.c 0 (multLeafBasisVec S hgh i))) *
      coeff (Finsupp.single i 1) (tau n hn ⟨x, hx⟩) := by
    refine eq_of_k Pk Pkinj hd hN hT (PdAmem n x hx) (Subring.sum_mem _ fun i _ => hmem i) ?_
    rw [(Pk hd n).2.2.2.2.1 x, multiplicativeFormalGroup_lemma4 S hgh hcs hdseq]
    have e := map_sum (multiplicativeFormalGroupDef1 Pk hd n) (fun i => S.mono 0 (C (S.c 0 (multLeafBasisVec S hgh i))) *
      coeff (Finsupp.single i 1) (tau n hn ⟨x, hx⟩)) Finset.univ
    simp only [multiplicativeFormalGroupDef1, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Pk hd n).2.1, (Pk hd n).2.2.1, htk, multiplicativeFormalGroup_lemma1]
  rw [key]
  have hrk : (radiusShiftDown (p := p) c n)⁻¹ ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    have hb := (levelRadius_bounds (Fact.out : p.Prime) (n - c)).1
    have hpos : 0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    calc (radiusShiftDown (p := p) c n)⁻¹ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_anti₀ hpos hb
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
  have hsx := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S x
  refine multiplicativeFormalGroup_lemma7 S hN Finset.univ _ (fun i _ => hmem i)
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsx) fun i _ => ?_
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mul_le S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (monoC_mem S n _))
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (htmem n hn _ _))).trans ?_
  have hb := htbound n hn ⟨x, hx⟩ (Finsupp.single i 1)
  rw [multiplicativeFormalGroup_lemma2, pow_one] at hb
  have hci : ‖S.c 0 (multLeafBasisVec S hgh i)‖ ≤ ∑ j, ‖S.c 0 (multLeafBasisVec S hgh j)‖ :=
    Finset.single_le_sum (f := fun j => ‖S.c 0 (multLeafBasisVec S hgh j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc S.snorm (S.mono 0 (C (S.c 0 (multLeafBasisVec S hgh i)))) * S.snorm (coeff (Finsupp.single i 1) (tau n hn ⟨x, hx⟩))
      ≤ ‖S.c 0 (multLeafBasisVec S hgh i)‖ * ((radiusShiftDown (p := p) c n)⁻¹ * S.snorm x) :=
        mul_le_mul (multiplicativeFormalGroup_lemma6 hN hT _) hb (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _) (norm_nonneg _)
    _ ≤ (∑ j, ‖S.c 0 (multLeafBasisVec S hgh j)‖) * ((p : ℝ) ^ (1 / 2 : ℝ) * S.snorm x) :=
        mul_le_mul hci (mul_le_mul_of_nonneg_right hrk hsx)
          (mul_nonneg (inv_nonneg.mpr (levelRadius_pos₄ p _).le) hsx)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by ring

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
