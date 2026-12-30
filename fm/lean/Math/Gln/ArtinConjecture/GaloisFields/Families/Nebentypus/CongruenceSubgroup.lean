import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.FreeQuotient
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Topology
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusInvariants

section cong
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] (N : ℕ)

theorem mat_mul_lt {z : L} (hz : Valued.v z ≤ 1) (hz0 : z ≠ 0) (A C : Matrix (Fin N) (Fin N) L)
    (hA : ∀ i j, Valued.v (A i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z)
    (hC : ∀ i j, Valued.v (C i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z) (i j : Fin N) :
    Valued.v ((A * C) i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z := by
  have hne : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have e : A * C - 1 = (A - 1) * (C - 1) + (A - 1) + (C - 1) := by noncomm_ring
  have e' : (A * C) i j - (1 : Matrix (Fin N) (Fin N) L) i j =
      ((A - 1) * (C - 1)) i j + (A - 1) i j + (C - 1) i j := by
    rw [← Matrix.sub_apply, e, Matrix.add_apply, Matrix.add_apply]
  rw [e']
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (hA i j)) (hC i j)
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ hne fun k _ => ?_
  rw [Valuation.map_mul, Matrix.sub_apply, Matrix.sub_apply]
  calc Valued.v (A i k - (1 : Matrix (Fin N) (Fin N) L) i k) * Valued.v (C k j - (1 : Matrix (Fin N) (Fin N) L) k j)
      ≤ Valued.v (A i k - (1 : Matrix (Fin N) (Fin N) L) i k) * 1 := mul_le_mul' le_rfl ((hC k j).le.trans hz)
    _ < Valued.v z := by rw [mul_one]; exact hA i k

def ValuationCongruenceSubgroup (z : L) (hz : Valued.v z ≤ 1) (hz0 : z ≠ 0) : Subgroup (GL (Fin N) L) where
  carrier := {g | ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z ∧
    Valued.v ((g⁻¹ : GL (Fin N) L).val i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z}
  one_mem' := by
    have h0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v z := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hz0
    simp only [Set.mem_ofPred_eq, inv_one, Units.val_one, sub_self, map_zero]
    exact fun _ _ => ⟨h0, h0⟩
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    intro i j
    refine ⟨mat_mul_lt N hz hz0 g.val h.val (fun i j => (hg i j).1) (fun i j => (hh i j).1) i j, ?_⟩
    rw [mul_inv_rev]
    exact mat_mul_lt N hz hz0 (h⁻¹).val (g⁻¹).val (fun i j => (hh i j).2) (fun i j => (hg i j).2) i j
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq, inv_inv] at hg ⊢
    exact fun i j => ⟨(hg i j).2, (hg i j).1⟩

theorem mem_valuationCongruenceSubgroup {z : L} {hz : Valued.v z ≤ 1} {hz0 : z ≠ 0} {g : GL (Fin N) L} :
    g ∈ ValuationCongruenceSubgroup N z hz hz0 ↔ ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z ∧
      Valued.v ((g⁻¹ : GL (Fin N) L).val i j - (1 : Matrix (Fin N) (Fin N) L) i j) < Valued.v z := Iff.rfl

theorem isOpen_valuationCongruenceSubgroup (z : L) (hz : Valued.v z ≤ 1) (hz0 : z ≠ 0) : IsOpen (ValuationCongruenceSubgroup N z hz hz0 : Set (GL (Fin N) L)) := by
  have hb : IsOpen {x : L | Valued.v x < Valued.v z} := by
    have h := Valued.isOpen_ball (Γ₀ := WithZero (Multiplicative ℤ)) L ((Valued.v : Valuation L (WithZero (Multiplicative ℤ))).restrict z)
    have e : {x : L | Valued.v x < Valued.v z} = {x : L | (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).restrict x <
        (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).restrict z} := by
      ext x; exact (Valuation.restrict_lt_iff (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))).symm
    rw [e]; exact h
  have e : (ValuationCongruenceSubgroup N z hz hz0 : Set (GL (Fin N) L)) = ⋂ i, ⋂ j,
      ((fun g : GL (Fin N) L => g.val i j - (1 : Matrix (Fin N) (Fin N) L) i j) ⁻¹' {x | Valued.v x < Valued.v z} ∩
       (fun g : GL (Fin N) L => (g⁻¹ : GL (Fin N) L).val i j - (1 : Matrix (Fin N) (Fin N) L) i j) ⁻¹'
        {x | Valued.v x < Valued.v z}) := by
    ext g
    simp only [SetLike.mem_coe, mem_valuationCongruenceSubgroup, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (hb.preimage ?_).inter (hb.preimage ?_)
  · exact (Units.continuous_val.matrix_elem i j).sub continuous_const
  · exact (Units.continuous_coe_inv.matrix_elem i j).sub continuous_const
end cong

section spec
variable {B : Base} (D : Datum B)

def zp (w : RamanujanSelberg.Pl D.K) (M : ℕ) : w.adicCompletion D.K :=
  algebraMap D.K (w.adicCompletion D.K) ((B.p : 𝓞 D.K) : D.K) ^ M

theorem valuation_congruenceModulus_le_one (w : RamanujanSelberg.Pl D.K) (M : ℕ) : Valued.v (zp D w M) ≤ 1 := by
  rw [zp, map_pow]
  exact pow_le_one' (ArtinGaloisProofs.NebentypusDeterminant.v_le_one w _) M

theorem congruenceModulus_ne_zero (w : RamanujanSelberg.Pl D.K) (M : ℕ) : zp D w M ≠ 0 := by
  unfold zp
  refine pow_ne_zero _ ?_
  rw [map_ne_zero_iff _ (algebraMap D.K (w.adicCompletion D.K)).injective]
  have : ((B.p : 𝓞 D.K) : D.K) = (B.p : D.K) := by simp
  rw [this]
  exact_mod_cast B.fp.out.ne_zero

theorem le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem exp_pow (M : ℕ) : WithZero.exp (-1 : ℤ) ^ M = WithZero.exp (-(M : ℤ)) := by
  induction M with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; push_cast; ring

theorem valuation_congruenceModulus_le_exp_neg {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) (M : ℕ) :
    Valued.v (zp D w M) ≤ WithZero.exp (-(M : ℤ)) := by
  have h1 : Valued.v (algebraMap D.K (w.adicCompletion D.K) ((B.p : 𝓞 D.K) : D.K)) < 1 :=
    (ArtinGaloisProofs.NebentypusDeterminant.v_lt_iff w _).2 (ArtinGaloisProofs.NebentypusWeightPart.p_mem_of_In hw)
  rw [zp, map_pow, ← exp_pow]
  exact pow_le_pow_left' (le_exp_neg_one h1) M

theorem valuation_blockDet_sub_one_lt_one (w : RamanujanSelberg.Pl D.K) (k : ℕ) {z : w.adicCompletion D.K} {hz : Valued.v z ≤ 1} {hz0 : z ≠ 0}
    {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ ValuationCongruenceSubgroup D.N z hz hz0) : Valued.v (lowerBlockDet D k g - 1) < 1 := by
  have hlt : ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) < 1 :=
    fun i j => lt_of_lt_of_le (hg i j).1 hz
  have h1 : ∀ i j : Fin D.N, Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 : ∀ i j, Valued.v (g.val i j) ≤ 1 := by
    intro i j
    have := Valuation.map_add_le Valued.v (hlt i j).le (h1 i j)
    rwa [sub_add_cancel] at this
  have := ArtinGaloisProofs.NebentypusDeterminant.det_sub_lt Valued.v (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => g.val i j)
    (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => (1 : GL (Fin D.N) (w.adicCompletion D.K)).val i j)
    (fun i j => h2 i j) (fun i j => h1 i j) (fun i j => hlt i j)
  have e1 : lowerBlockDet D k (1 : GL (Fin D.N) (w.adicCompletion D.K)) = 1 := ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one w k
  unfold lowerBlockDet at e1 ⊢
  rwa [e1] at this

theorem inverseNebentypus_one (c : Coef B) (n j : ℕ) (u : FiniteAdelicGL₁₁ D) (hq : ∃ r : WeightGroup D, r ^ (B.p ^ j) = (normDetCharacter D u)⁻¹)
    (hl : logLowerBlockDet D n u = 1) : inverseNebentypus D c n (aFree D c n j) u = 1 := by
  obtain ⟨r, hr⟩ := hq
  apply Units.ext
  have h1 : Ideal.Quotient.mk (aFree D c n j)
      (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (normDetCharacter D u)⁻¹)) = 1 := by
    rw [← hr, ← map_one (Ideal.Quotient.mk (aFree D c n j)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl ⟨r, rfl⟩)
  show Ideal.Quotient.mk (aFree D c n j) (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (normDetCharacter D u)⁻¹) *
    LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n u)⁻¹) = 1
  have h2 : LevelWeightDiamondAlgebra.of D c (1 : DiamondGroupModPow D n) = 1 := map_one (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))
  rw [hl, inv_one, h2, mul_one, h1]

end spec

set_option maxHeartbeats 800000 in
theorem nebentypusSmallLevel' (hS : WeightRingProperties) : ∀ (B : Base) (D : Datum B) (c : Coef B) (n j cc : ℕ), 1 ≤ cc →
    ∃ J' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)),
      (∀ w, IsOpen (J' w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) ∧
      ∀ u ∈ LevelSubgroup D n cc, (∀ w, D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → atW D w u ∈ J' w) →
        inverseNebentypus D c n (aFree D c n j) u = 1 := by
  intro B D c n j cc _
  haveI : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := zW hS D c
  have hLN := ArtinGalois.Fam.locNorm_holds
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ PrimePowerImageOpenSubgroup D j := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one (PrimePowerImageOpenSubgroup D j) h.choose
      obtain ⟨_, _, hc3⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M0, hM0⟩ := ((ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)).image mf).bddAbove
  refine ⟨fun w => ValuationCongruenceSubgroup D.N (zp D w (M0 + 1)) (valuation_congruenceModulus_le_one D w _) (congruenceModulus_ne_zero D w _), fun w => isOpen_valuationCongruenceSubgroup _ _ _ _, ?_⟩
  intro u _ hu
  have hW : normDetCharacter D u ∈ PrimePowerImageOpenSubgroup D j := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq]
    apply ArtinGaloisProofs.NebentypusWeightPart.fp_mem (PrimePowerImageOpenSubgroup D j).toSubgroup
    intro w hw
    have h : ∃ v : D.P, PlaceLiesAbove w v.1 := by
      obtain ⟨v, hv, hov⟩ := hw
      exact ⟨⟨v, hv⟩, hov⟩
    rw [dif_pos h]
    have hg := (mem_valuationCongruenceSubgroup D.N).1 (hu w (by obtain ⟨v, hv, hov⟩ := hw; exact ⟨v, Or.inl hv, hov⟩))
    have h1 := (hg (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D)).1
    rw [Matrix.one_apply_eq] at h1
    have ha : Valued.v ((atW D w u).val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D) - 1) ≤ WithZero.exp (-(mf w : ℤ)) := by
      refine (h1.le.trans (valuation_congruenceModulus_le_exp_neg D hw _)).trans ?_
      rw [WithZero.exp_le_exp]
      have := hM0 ⟨w, hw, rfl⟩
      omega
    have ha1 : Valued.v ((atW D w u).val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D)) = 1 := by
      have h2 : Valued.v ((atW D w u).val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D) - 1) <
          Valued.v (1 : w.adicCompletion D.K) := by
        rw [map_one]; exact lt_of_lt_of_le h1 (valuation_congruenceModulus_le_one D w _)
      exact (Valuation.map_eq_of_sub_lt _ h2).trans (map_one _)
    obtain ⟨_, hex, _⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
    obtain ⟨y0, hy0⟩ := hex (ArtinGaloisProofs.NebentypusWeightPart.toUnit _ ha1)
    have hspec := Classical.epsilon_spec (p := fun y : (h.choose.1.adicCompletionIntegers D.F)ˣ =>
      IsNorm (D := D) (lowerBlockDet D (D.N - 1) (atW D w u))
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F))
      ⟨y0, by rw [ArtinGaloisProofs.NebentypusWeightPart.lowerBlockDet_eq_last_diagonal_entry]; exact hy0⟩
    have hmem := hmf w h (ArtinGaloisProofs.NebentypusWeightPart.toUnit _ ha1) (ArtinGaloisProofs.NebentypusWeightPart.yE h (atW D w u)) ha
      (by rw [ArtinGaloisProofs.NebentypusWeightPart.toUnit_val, ← ArtinGaloisProofs.NebentypusWeightPart.lowerBlockDet_eq_last_diagonal_entry]; exact hspec)
    exact zpow_mem hmem _
  have hL : logLowerBlockDet D n u = 1 := by
    rw [ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors]
    refine Subgroup.mem_bot.1 (ArtinGaloisProofs.NebentypusWeightPart.fp_mem (⊥ : Subgroup (DiamondGroupModPow D n))
      (fun w => w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (fun w => ArtinGaloisProofs.NebentypusDeterminant.fac n w u) ?_)
    intro w hw
    rw [Subgroup.mem_bot]
    by_cases h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n)
    · rw [ArtinGaloisProofs.NebentypusDeterminant.fac_eq n w u h]
      have hg := hu w (by obtain ⟨v, hv, hov⟩ := hw; exact ⟨v, Or.inr hv, hov⟩)
      have hd : Valued.v (lowerBlockDet D (B.b + 1) (atW D w u) - 1 * 1) < 1 := by
        rw [mul_one]; exact valuation_blockDet_sub_one_lt_one D w (B.b + 1) hg
      have e1 := ArtinGaloisProofs.NebentypusDeterminant.eps_mul h.choose_spec (map_one Valued.v) (map_one Valued.v) hd
      have e0 := ArtinGaloisProofs.NebentypusDeterminant.eps_mul h.choose_spec (map_one Valued.v) (map_one Valued.v)
        (x'' := (1 : w.adicCompletion D.K)) (by rw [mul_one, sub_self, map_zero]; exact zero_lt_one)
      have h1 : Classical.epsilon (ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf w (D.q h.choose n) (1 : w.adicCompletion D.K)) = 1 :=
        left_eq_mul.1 e0
      rw [e1, h1, mul_one, map_one, toAdd_one, Pi.single_zero, ofAdd_zero, one_zpow]
    · unfold ArtinGaloisProofs.NebentypusDeterminant.fac
      rw [dif_neg h]
  obtain ⟨r, hr⟩ := (PrimePowerImageOpenSubgroup D j).inv_mem hW
  exact inverseNebentypus_one D c n j u ⟨r, hr⟩ hL

end ArtinGaloisProofs.NebentypusInvariants
