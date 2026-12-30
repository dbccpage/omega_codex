import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGaloisProofs.FiniteModelCoefficientChange.algG

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section bc
variable (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R]
  (φR : f.range →+* R)
  (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)

def bcL : MaW D c (DescendedBasicLattice c W0) f.range →ₗ[c.O] MaW D c (DescendedBasicLattice c W0) R :=
  LinearMap.rTensor (DescendedBasicLattice c W0) (coeffRingLinearMap f φR hφ)

theorem coeffChangeModule_eq_bcL : coeffChangeModule W0 f φR hφ = ⇑(bcL W0 f φR hφ) := rfl

theorem coeffChangeModule_tmul (a : f.range) (v : DescendedBasicLattice c W0) : coeffChangeModule W0 f φR hφ (a ⊗ₜ[c.O] v) = φR a ⊗ₜ[c.O] v := rfl

theorem coeffChangeModule_add (X Y : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (X + Y) = coeffChangeModule W0 f φR hφ X + coeffChangeModule W0 f φR hφ Y := by
  rw [coeffChangeModule_eq_bcL]; exact map_add _ _ _

theorem coeffChangeModule_zero : coeffChangeModule W0 f φR hφ 0 = 0 := by
  rw [coeffChangeModule_eq_bcL]; exact map_zero _

theorem coeffChangeModule_sum {ι : Type} (s : Finset ι) (X : ι → MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (∑ i ∈ s, X i) = ∑ i ∈ s, coeffChangeModule W0 f φR hφ (X i) := by
  rw [coeffChangeModule_eq_bcL]; exact map_sum _ _ _

theorem coeffChangeModule_smul (a : f.range) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (a • X) = φR a • coeffChangeModule W0 f φR hφ X := by
  induction X using TensorProduct.induction_on with
  | zero => rw [smul_zero, coeffChangeModule_zero, smul_zero]
  | tmul b v =>
    rw [TensorProduct.smul_tmul', coeffChangeModule_tmul, coeffChangeModule_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, coeffChangeModule_add, hx, hy, coeffChangeModule_add, smul_add]

theorem coeffChangeModule_baseChange (T : DescendedBasicLattice c W0 →ₗ[c.O] DescendedBasicLattice c W0) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (LinearMap.baseChange f.range T X) = LinearMap.baseChange R T (coeffChangeModule W0 f φR hφ X) := by
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero, coeffChangeModule_zero, map_zero]
  | tmul b v => rw [LinearMap.baseChange_tmul, coeffChangeModule_tmul, coeffChangeModule_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, coeffChangeModule_add, hx, hy, coeffChangeModule_add, map_add]

theorem coeffChangeModule_scAct (r : Ql B.p) (g : PadicGeneralLinearProduct D) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (scAct D (DescendedBasicLattice c W0) f.range r g X) = scAct D (DescendedBasicLattice c W0) R r g (coeffChangeModule W0 f φR hφ X) := by
  unfold scAct
  split_ifs with h
  · exact coeffChangeModule_baseChange W0 f φR hφ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coeffChangeModule_zero]

theorem coeffChangeModule_twAct {U : Type} (act : U → PadicGeneralLinearProduct D) (εA : U → (f.range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : f.range) = (εR u : R)) (u : U) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (twAct (DescendedBasicLattice c W0) f.range act εA u X) = twAct (DescendedBasicLattice c W0) R act εR u (coeffChangeModule W0 f φR hφ X) := by
  unfold twAct
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, coeffChangeModule_smul, coeffChangeModule_baseChange, hε]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coeffChangeModule_zero]

theorem linearMap_ext_coeffChangeModule (F G : MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (h : ∀ X, F (coeffChangeModule W0 f φR hφ X) = G (coeffChangeModule W0 f φR hφ X)) : F = G := by
  apply LinearMap.ext
  intro Y
  induction Y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r v =>
    have e : r ⊗ₜ[c.O] v = r • coeffChangeModule W0 f φR hφ ((1 : f.range) ⊗ₜ[c.O] v) := by
      rw [coeffChangeModule_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem twRep_coeffChangeModule {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (εA : U → (f.range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : f.range) = (εR u : R))
    (hA : twAct (DescendedBasicLattice c W0) f.range act εA 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) f.range act εA (u * v) =
      twAct (DescendedBasicLattice c W0) f.range act εA u * twAct (DescendedBasicLattice c W0) f.range act εA v) :
    (twAct (DescendedBasicLattice c W0) R act εR 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) R act εR (u * v) =
      twAct (DescendedBasicLattice c W0) R act εR u * twAct (DescendedBasicLattice c W0) R act εR v) ∧
    ∀ u X, coeffChangeModule W0 f φR hφ (twRep (DescendedBasicLattice c W0) f.range act εA u X) =
      twRep (DescendedBasicLattice c W0) R act εR u (coeffChangeModule W0 f φR hφ X) := by
  have hR : twAct (DescendedBasicLattice c W0) R act εR 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) R act εR (u * v) =
      twAct (DescendedBasicLattice c W0) R act εR u * twAct (DescendedBasicLattice c W0) R act εR v := by
    refine ⟨linearMap_ext_coeffChangeModule W0 f φR hφ _ _ fun X => ?_, fun u v => linearMap_ext_coeffChangeModule W0 f φR hφ _ _ fun X => ?_⟩
    · rw [← coeffChangeModule_twAct W0 f φR hφ act εA εR hε, hA.1]; rfl
    · rw [Module.End.mul_apply, ← coeffChangeModule_twAct W0 f φR hφ act εA εR hε, ← coeffChangeModule_twAct W0 f φR hφ act εA εR hε,
        ← coeffChangeModule_twAct W0 f φR hφ act εA εR hε, hA.2, Module.End.mul_apply]
  refine ⟨hR, fun u X => ?_⟩
  unfold twRep
  rw [dif_pos hA, dif_pos hR]
  exact coeffChangeModule_twAct W0 f φR hφ act εA εR hε u X

end bc
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange


set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGaloisProofs.FiniteModelCoefficientChange.algG

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section quot
variable (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range)

theorem rangeToQuotientHom_rangeRestrict (m : ℕ) (s : LevelWeightDiamondAlgebra D c n) : rangeToQuotientHom f I m (f.rangeRestrict s) = Ideal.Quotient.mk (aG f I m) s := by
  apply (levelQuotientEquiv₂ f I m).injective
  show (levelQuotientEquiv₂ f I m) ((levelQuotientEquiv₂ f I m).symm (Ideal.Quotient.mk (I m) _)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem hφm (m : ℕ) (o : c.O) :
    rangeToQuotientHom f I m (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ aG f I m) o := by
  rw [rangeToQuotientHom_rangeRestrict]; rfl

theorem sub_mem_of_rangeToQuotientHom_eq (m : ℕ) {a a' : f.range} (h : rangeToQuotientHom f I m a = rangeToQuotientHom f I m a') : a - a' ∈ I m := by
  have h' : Ideal.Quotient.mk (I m) a = Ideal.Quotient.mk (I m) a' := (levelQuotientEquiv₂ f I m).symm.injective h
  exact Ideal.Quotient.eq.1 h'

theorem hεm (m : ℕ) (u : FiniteAdelicGL₁₁ D) :
    rangeToQuotientHom f I m ((nebentypusUnitOverRange f u : (f.range)ˣ) : f.range) = ((inverseNebentypus D c n (aG f I m) u : (LevelWeightDiamondAlgebra D c n ⧸ aG f I m)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ aG f I m) := by
  show rangeToQuotientHom f I m (f.rangeRestrict (inverseNebentypusUnit D c n u : LevelWeightDiamondAlgebra D c n)) = _
  rw [rangeToQuotientHom_rangeRestrict]; rfl

theorem zero_of_mem (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (a : f.range) (h : ∀ m, a ∈ I m) : a = 0 := by
  have hp : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
  have hle : ‖(a : Ql B.p)‖ ≤ 0 := ge_of_tendsto' ht (fun m => (hI m a).1 (h m))
  exact Subtype.ext (norm_le_zero_iff.1 hle)

theorem coord_coeffChangeModule (W0 : BasicWeightData D) {R : Type} [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
    (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
    {ι : Type} (b : Module.Basis ι c.O (DescendedBasicLattice c W0)) (X : MaW D c (DescendedBasicLattice c W0) f.range) (k : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (coeffChangeModule W0 f φR hφ X) k = φR (TensorProduct.equivFinsuppOfBasisRight b X k) := by
  induction X using TensorProduct.induction_on with
  | zero => rw [coeffChangeModule_zero, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, map_zero]
  | tmul a v =>
    rw [coeffChangeModule_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact ((coeffRingLinearMap f φR hφ).map_smul (b.repr v k) a).symm
  | add x y hx hy => rw [coeffChangeModule_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, map_add]

theorem sep (W0 : BasicWeightData D) (hfree : Module.Free c.O (DescendedBasicLattice c W0))
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (X Y : MaW D c (DescendedBasicLattice c W0) f.range)
    (h : ∀ m, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X = coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) Y) : X = Y := by
  let b := Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)
  apply (TensorProduct.equivFinsuppOfBasisRight (M := f.range) b).injective
  refine Finsupp.ext fun k => ?_
  apply sub_eq_zero.1
  apply zero_of_mem f I hI
  intro m
  have e := congrArg (fun Z => TensorProduct.equivFinsuppOfBasisRight b Z k) (h m)
  simp only [coord_coeffChangeModule] at e
  exact sub_mem_of_rangeToQuotientHom_eq f I m e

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

theorem norm_unit (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hU : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (w : RamanujanSelberg.Pl D.K) (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : f.range) := by
  apply hU
  rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (not_dvd_Rn hw))
end unit

section tw
variable (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range)

theorem twA (hfree : Module.Free c.O (DescendedBasicLattice c W0))
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (cc : ℕ) (hop : ∀ m, OpHyp D c W0 n (aG f I m) cc) :
    twAct (DescendedBasicLattice c W0) f.range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1) 1 = 1 ∧
      ∀ u v, twAct (DescendedBasicLattice c W0) f.range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1) (u * v) =
        twAct (DescendedBasicLattice c W0) f.range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1) u *
          twAct (DescendedBasicLattice c W0) f.range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1) v := by
  have hb := fun m => coeffChangeModule_twAct W0 f (rangeToQuotientHom f I m) (hφm f I m) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => nebentypusUnitOverRange f u.1) (fun u => inverseNebentypus D c n (aG f I m) u.1) (fun u => hεm f I m u.1)
  refine ⟨LinearMap.ext fun X => sep f I W0 hfree hI _ _ fun m => ?_,
    fun u v => LinearMap.ext fun X => sep f I W0 hfree hI _ _ fun m => ?_⟩
  · rw [hb, (hop m).2.2.2.1]; rfl
  · rw [hb, (hop m).2.2.2.2, Module.End.mul_apply, Module.End.mul_apply, hb, hb]

end tw
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange

