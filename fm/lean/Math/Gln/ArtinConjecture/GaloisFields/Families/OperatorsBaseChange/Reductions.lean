import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalityAndBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section basic
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {I : ℕ → Ideal (chS f).range}

def toLevelQuotientHom (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) :
    (chS f).range →+* LevelWeightDiamondAlgebra D c n ⧸ aI f I m :=
  (levelQuotientEquiv f I m).symm.toRingHom.comp (Ideal.Quotient.mk (I m))

theorem pointReduction_rangeRestrict (m : ℕ) (s : LevelWeightDiamondAlgebra D c n) :
    toLevelQuotientHom f I m ((chS f).rangeRestrict s) = Ideal.Quotient.mk (aI f I m) s := by
  show (levelQuotientEquiv f I m).symm (Ideal.Quotient.mk (I m) _) = _
  rw [RingEquiv.symm_apply_eq]
  rfl

theorem pointReduction_algebraMap (m : ℕ) (o : c.O) :
    toLevelQuotientHom f I m ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) o := by
  rw [pointReduction_rangeRestrict]
  rfl

theorem pointReduction_inverseNebentypusUnit (m : ℕ) (u : FiniteAdelicGL₁₁ D) :
    Units.map (toLevelQuotientHom f I m).toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) =
      inverseNebentypus D c n (aI f I m) u :=
  Units.ext (pointReduction_rangeRestrict m _)

theorem eq_zero_of_pointReduction_eq_zero (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hp : ‖((B.p : ℕ) : Ql B.p)‖ < 1) (a : (chS f).range) (h : ∀ m, toLevelQuotientHom f I m a = 0) : a = 0 := by
  apply Subtype.ext
  have h2 : ∀ m, ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m := fun m => by
    have h1 : Ideal.Quotient.mk (I m) a = 0 := (levelQuotientEquiv f I m).symm.injective (by rw [map_zero]; exact h m)
    exact (hI m a).1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  have h3 : ‖(a : Ql B.p)‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) h2
  exact norm_le_zero_iff.1 h3

end basic

section change
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : (chS f).range →+* R}
  {hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o}

theorem coefficientChangeMap_zero : coefficientChangeMap₂ W0 f φR hφ 0 = 0 := by
  letI := imageRingAlgebra f
  exact map_zero (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ))

theorem coefficientChangeMap_sum {ι : Type} (s : Finset ι) (g : ι → @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    coefficientChangeMap₂ W0 f φR hφ (∑ i ∈ s, g i) = ∑ i ∈ s, coefficientChangeMap₂ W0 f φR hφ (g i) := by
  letI := imageRingAlgebra f
  exact map_sum (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)) g s

theorem coefficientChangeMap_add (m m' : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    coefficientChangeMap₂ W0 f φR hφ (m + m') = coefficientChangeMap₂ W0 f φR hφ m + coefficientChangeMap₂ W0 f φR hφ m' := by
  letI := imageRingAlgebra f
  exact map_add (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)) m m'

theorem coefficientChangeMap_smul (a : (chS f).range) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (a • m) = φR a • coefficientChangeMap₂ W0 f φR hφ m := by
  letI := imageRingAlgebra f
  induction m using TensorProduct.induction_on with
  | zero => simp [coefficientChangeMap₂]
  | tmul x v =>
    rw [TensorProduct.smul_tmul']
    simp only [coefficientChangeMap₂, LinearMap.rTensor_tmul]
    rw [TensorProduct.smul_tmul']
    congr 1
    exact map_mul φR a x
  | add x y hx hy =>
    rw [smul_add, coefficientChangeMap_add, coefficientChangeMap_add, hx, hy, smul_add]

theorem coefficientChangeMap_baseChange (g : (DescendedBasicLattice c W0) →ₗ[c.O] (DescendedBasicLattice c W0)) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (LinearMap.baseChange (chS f).range g m) = LinearMap.baseChange R g (coefficientChangeMap₂ W0 f φR hφ m) := by
  letI := imageRingAlgebra f
  induction m using TensorProduct.induction_on with
  | zero => rw [map_zero, coefficientChangeMap_zero, map_zero]
  | tmul x v => rfl
  | add x y hx hy => rw [map_add, coefficientChangeMap_add, coefficientChangeMap_add, hx, hy, map_add]

theorem coefficientChangeMap_scaledAction (r : Ql B.p) (g : PadicGeneralLinearProduct D) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (scAct D (DescendedBasicLattice c W0) (chS f).range r g m) = scAct D (DescendedBasicLattice c W0) R r g (coefficientChangeMap₂ W0 f φR hφ m) := by
  letI := imageRingAlgebra f
  unfold scAct
  split_ifs with h
  · exact coefficientChangeMap_baseChange _ m
  · simp only [LinearMap.zero_apply, coefficientChangeMap_zero]

theorem bcM_zRg (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (zRg D c W0 (chS f).range w π m) = zRg D c W0 R w π (coefficientChangeMap₂ W0 f φR hφ m) := by
  letI := imageRingAlgebra f
  unfold zRg
  split_ifs with h
  · exact coefficientChangeMap_scaledAction _ _ m
  · simp only [LinearMap.zero_apply, coefficientChangeMap_zero]

end change

def monoidActionOverImage {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (x : FiniteAdelicGL₁₁ D) :
    (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range) :=
  letI := imageRingAlgebra f
  (chS f).rangeRestrict (monoidActionScalar D c n x) • scAct D (DescendedBasicLattice c W0) (chS f).range 1 (pPart D x)

theorem detect {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D) {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    {I : ℕ → Ideal (chS f).range}
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hp : ‖((B.p : ℕ) : Ql B.p)‖ < 1) (x y : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f))
    (h : ∀ m, coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) x = coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) y) : x = y := by
  letI := imageRingAlgebra f
  haveI := (descendedLatticeFreeSpanning_holds D c W0).1
  haveI := (descendedLatticeFreeSpanning_holds D c W0).2.1
  let b := Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)
  let bA := Algebra.TensorProduct.basis (chS f).range b
  refine bA.repr.injective (Finsupp.ext fun k => sub_eq_zero.1 (eq_zero_of_pointReduction_eq_zero hI hp _ fun m => ?_))
  have key : ∀ z : MaW D c (DescendedBasicLattice c W0) (chS f).range,
      toLevelQuotientHom f I m (bA.repr z k) = (Algebra.TensorProduct.basis (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) b).repr
        (coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) z) k := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [coefficientChangeMap_zero]
    | tmul a v =>
      show toLevelQuotientHom f I m (bA.repr (a ⊗ₜ v) k) = (Algebra.TensorProduct.basis _ b).repr ((toLevelQuotientHom f I m a) ⊗ₜ v) k
      simp only [bA, Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        map_mul]
      congr 1
      exact pointReduction_algebraMap m _
    | add u v hu hv => rw [map_add, Finsupp.add_apply, map_add, hu, hv, coefficientChangeMap_add, map_add, Finsupp.add_apply]
  rw [map_sub, key, key, h m, sub_self]

theorem norm_p {B : Base} : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
  haveI := B.hp
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)) B.p, norm_algebraMap']
  exact Padic.norm_p_lt_one

end ArtinGaloisProofs.OperatorsCoefficientChange
