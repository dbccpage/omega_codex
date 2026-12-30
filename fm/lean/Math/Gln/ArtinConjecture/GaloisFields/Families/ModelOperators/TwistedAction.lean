import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.TwistedRepresentation
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGalois.Fam.imageRingAlgebra

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section quot
variable (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range)

theorem phm_rangeRestrict_eq_mk (m : ℕ) (s : LevelWeightDiamondAlgebra D c n) : toLevelQuotient f I m ((chS f).rangeRestrict s) = Ideal.Quotient.mk (aI f I m) s := by
  apply (levelQuotientEquiv f I m).injective
  show (levelQuotientEquiv f I m) ((levelQuotientEquiv f I m).symm (Ideal.Quotient.mk (I m) _)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem hφm (m : ℕ) (o : c.O) :
    toLevelQuotient f I m ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) o := by
  rw [phm_rangeRestrict_eq_mk]; rfl

theorem sub_mem_of_phm_eq (m : ℕ) {a a' : (chS f).range} (h : toLevelQuotient f I m a = toLevelQuotient f I m a') : a - a' ∈ I m := by
  have h' : Ideal.Quotient.mk (I m) a = Ideal.Quotient.mk (I m) a' := (levelQuotientEquiv f I m).symm.injective h
  exact Ideal.Quotient.eq.1 h'

theorem hεm (m : ℕ) (u : FiniteAdelicGL₁₁ D) :
    toLevelQuotient f I m ((epsA f u : ((chS f).range)ˣ) : (chS f).range) = ((inverseNebentypus D c n (aI f I m) u : (LevelWeightDiamondAlgebra D c n ⧸ aI f I m)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ aI f I m) := by
  show toLevelQuotient f I m ((chS f).rangeRestrict (inverseNebentypusUnit D c n u : LevelWeightDiamondAlgebra D c n)) = _
  rw [phm_rangeRestrict_eq_mk]; rfl

theorem zero_of_mem (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (a : (chS f).range) (h : ∀ m, a ∈ I m) : a = 0 := by
  have hp : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
  have hle : ‖(a : Ql B.p)‖ ≤ 0 := ge_of_tendsto' ht (fun m => (hI m a).1 (h m))
  exact Subtype.ext (norm_le_zero_iff.1 hle)

theorem coord_coefficientChangeMap (W0 : BasicWeightData D) {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
    {ι : Type} (b : Module.Basis ι c.O (DescendedBasicLattice c W0)) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) (k : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (coefficientChangeMap₂ W0 f φR hφ X) k = φR (TensorProduct.equivFinsuppOfBasisRight b X k) := by
  induction X using TensorProduct.induction_on with
  | zero => rw [coefficientChangeMap_zero₂, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, map_zero]
  | tmul a v =>
    rw [coefficientChangeMap_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact ((bcO f φR hφ).map_smul (b.repr v k) a).symm
  | add x y hx hy => rw [coefficientChangeMap_add₂, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, map_add]

theorem sep (W0 : BasicWeightData D) (hfree : Module.Free c.O (DescendedBasicLattice c W0))
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (X Y : MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (h : ∀ m, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X = coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) Y) : X = Y := by
  let b := Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)
  apply (TensorProduct.equivFinsuppOfBasisRight (M := (chS f).range) b).injective
  refine Finsupp.ext fun k => ?_
  apply sub_eq_zero.1
  apply zero_of_mem f I hI
  intro m
  have e := congrArg (fun Z => TensorProduct.equivFinsuppOfBasisRight b Z k) (h m)
  simp only [coord_coefficientChangeMap] at e
  exact sub_mem_of_phm_eq f I m e

end quot

section unit
theorem not_dvd_Rn {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : ¬ B.p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have hpp : B.p.Prime := Fact.out
  have := w.isMaximal
  let F := 𝓞 D.K ⧸ w.asIdeal
  let _ : Field F := Ideal.Quotient.field _
  have : Finite F := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite F
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hd
  have h0 : (B.p : F) = 0 := by
    have := (prime_dvd_char_iff_dvd_card (R := F) B.p).2 hd
    exact (ringChar.spec F B.p).2 ((Nat.prime_dvd_prime_iff_eq hpp (CharP.char_is_prime F _)).1 this).symm.dvd
  have hmem : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact h0
  obtain ⟨v, hv, hov⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.In_S0_of_p hmem
  obtain ⟨v', hv', hov'⟩ := hw
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hov'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'.elim
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n hv

theorem norm_unit (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hU : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (w : RamanujanSelberg.Pl D.K) (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : (chS f).range) := by
  apply hU
  rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (not_dvd_Rn hw))
end unit

section tw
variable (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range)

theorem twA (hfree : Module.Free c.O (DescendedBasicLattice c W0))
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (cc : ℕ) (hop : ∀ m, OpHyp D c W0 n (aI f I m) cc) :
    twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) 1 = 1 ∧
      ∀ u v, twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) (u * v) =
        twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) u *
          twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) v := by
  have hb := fun m => coefficientChangeMap_twAct W0 f (toLevelQuotient f I m) (hφm f I m) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => epsA f u.1) (fun u => inverseNebentypus D c n (aI f I m) u.1) (fun u => hεm f I m u.1)
  refine ⟨LinearMap.ext fun X => sep f I W0 hfree hI _ _ fun m => ?_,
    fun u v => LinearMap.ext fun X => sep f I W0 hfree hI _ _ fun m => ?_⟩
  · rw [hb, (hop m).2.2.2.1]; rfl
  · rw [hb, (hop m).2.2.2.2, Module.End.mul_apply, Module.End.mul_apply, hb, hb]

end tw
end ArtinGaloisProofs.ModelOperatorBaseChange
