import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.TwistedAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGaloisProofs.FiniteModelCoefficientChange.algG

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section gen
variable (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ)

def operatorSumFormula (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (F : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range) (g : FiniteAdelicGL₁₁ D) : MaW D c (DescendedBasicLattice c W0) f.range :=
  ∑ x ∈ Rs, actA x (F (g * x))

variable {R : Type} [CommRing R] [Algebra c.O R] (φR : f.range →+* R)
  (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
  (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))

def bcF (hρ : ∀ (u : LevelSubgroup D n cc) X, coeffChangeModule W0 f φR hφ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f) u X) =
      ρR u (coeffChangeModule W0 f φR hφ X))
    (F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))) : Fu D (LevelSubgroup D n cc) ρR :=
  ⟨fun g => coeffChangeModule W0 f φR hφ (F.1 g), fun u g => by
    show coeffChangeModule W0 f φR hφ (F.1 (g * u)) = _
    rw [F.2 u g, hρ]⟩

theorem sum_eq_coeffChangeModule_operatorSumFormula (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (actR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hact : ∀ x ∈ Rs, ∀ X, coeffChangeModule W0 f φR hφ (actA x X) = actR x (coeffChangeModule W0 f φR hφ X))
    (F : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range) (F' : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R)
    (hF : ∀ g, F' g = coeffChangeModule W0 f φR hφ (F g)) (g : FiniteAdelicGL₁₁ D) :
    ∑ x ∈ Rs, actR x (F' (g * x)) = coeffChangeModule W0 f φR hφ (operatorSumFormula W0 f Rs actA F g) := by
  unfold operatorSumFormula
  rw [coeffChangeModule_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hF, hact x hx]

theorem link (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (actR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hact : ∀ x ∈ Rs, ∀ X, coeffChangeModule W0 f φR hφ (actA x X) = actR x (coeffChangeModule W0 f φR hφ X))
    (op : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
    (hop : ∀ F g, (Rep.fn D op F).1 g = operatorSumFormula W0 f Rs actA F.1 g)
    (ψR : FuR D (LevelSubgroup D n cc) ρR ⟶ FuR D (LevelSubgroup D n cc) ρR)
    (hψ : ∀ F g, (Rep.fn D ψR F).1 g = ∑ x ∈ Rs, actR x (F.1 (g * x)))
    (y' : Fu D (LevelSubgroup D n cc) ρR) (y : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
    (h : ∀ g, y'.1 g = coeffChangeModule W0 f φR hφ (y.1 g)) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D ψR y').1 g = coeffChangeModule W0 f φR hφ ((Rep.fn D op y).1 g) := by
  rw [hψ, hop]
  exact sum_eq_coeffChangeModule_operatorSumFormula W0 f φR hφ Rs actA actR hact y.1 y'.1 h g

end gen

section quot
variable (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) (cc : ℕ)
  (hsep : ∀ X Y : MaW D c (DescendedBasicLattice c W0) f.range,
    (∀ m, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X = coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) Y) → X = Y)
  (hρ : ∀ m (u : LevelSubgroup D n cc) X, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m)
      (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f) u X) =
      coefficientModuleRep D c W0 n (aG f I m) cc u (coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X))
include hsep hρ

theorem mkOp (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (ψm : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aG f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aG f I m) cc))
    (actm : ∀ m, FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aG f I m) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ aG f I m]
      MaW D c (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aG f I m))
    (hact : ∀ m, ∀ x ∈ Rs, ∀ X, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) (actA x X) =
      actm m x (coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X))
    (hψ : ∀ m F g, (Rep.fn D (ψm m) F).1 g = ∑ x ∈ Rs, actm m x (F.1 (g * x))) :
    ∃ op : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)),
      ∀ F g, (Rep.fn D op F).1 g = operatorSumFormula W0 f Rs actA F.1 g := by
  have key : ∀ m (F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))) g,
      coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) (operatorSumFormula W0 f Rs actA F.1 g) =
        (Rep.fn D (ψm m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F)).1 g := by
    intro m F g
    rw [hψ]
    exact (sum_eq_coeffChangeModule_operatorSumFormula W0 f (rangeToQuotientHom f I m) (hφm f I m) Rs actA (actm m) (hact m) F.1 _ (fun _ => rfl) g).symm
  have hmem : ∀ F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)),
      operatorSumFormula W0 f Rs actA F.1 ∈ Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) := by
    intro F u g
    refine hsep _ _ fun m => ?_
    rw [key, (Rep.fn D (ψm m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F)).2 u g, hρ, key]
  let L : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) →ₗ[f.range]
      Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) :=
    { toFun := fun F => ⟨operatorSumFormula W0 f Rs actA F.1, hmem F⟩
      map_add' := fun F F' => by
        apply Subtype.ext; funext g
        show operatorSumFormula W0 f Rs actA (F.1 + F'.1) g = operatorSumFormula W0 f Rs actA F.1 g + operatorSumFormula W0 f Rs actA F'.1 g
        unfold operatorSumFormula
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r F => by
        apply Subtype.ext; funext g
        show operatorSumFormula W0 f Rs actA (r • F.1) g = r • operatorSumFormula W0 f Rs actA F.1 g
        unfold operatorSumFormula
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum] }
  refine ⟨Rep.ofHom ⟨L, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)⟩, fun F g => rfl⟩
  show operatorSumFormula W0 f Rs actA (fun g' => F.1 ((iK D γ)⁻¹ * g')) g = operatorSumFormula W0 f Rs actA F.1 ((iK D γ)⁻¹ * g)
  unfold operatorSumFormula
  simp only [mul_assoc]

theorem commOf (op1 op2 : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
    (ψ1 ψ2 : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aG f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aG f I m) cc))
    (l1 : ∀ m F g, (Rep.fn D (ψ1 m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F)).1 g =
      coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) ((Rep.fn D op1 F).1 g))
    (l2 : ∀ m F g, (Rep.fn D (ψ2 m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F)).1 g =
      coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) ((Rep.fn D op2 F).1 g))
    (hc : ∀ m, ψ1 m ≫ ψ2 m = ψ2 m ≫ ψ1 m) : op1 ≫ op2 = op2 ≫ op1 := by
  have L1 : ∀ m F, bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) (Rep.fn D op1 F) =
      Rep.fn D (ψ1 m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F) :=
    fun m F => Subtype.ext (funext fun g => (l1 m F g).symm)
  have L2 : ∀ m F, bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) (Rep.fn D op2 F) =
      Rep.fn D (ψ2 m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F) :=
    fun m F => Subtype.ext (funext fun g => (l2 m F g).symm)
  refine ArtinGaloisProofs.DoubleCosetLeftReps.hom_eq fun F g => hsep _ _ fun m => ?_
  have e := congrArg (fun ψ => (Rep.fn D ψ (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) F)).1 g) (hc m)
  simp only [ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp] at e ⊢
  change (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) (Rep.fn D op2 (Rep.fn D op1 F))).1 g =
    (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρ m) (Rep.fn D op1 (Rep.fn D op2 F))).1 g
  rw [L2, L1, L1, L2]
  exact e

end quot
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

def dct {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (t : FiniteAdelicGL₁₁ D) (Aop : M →ₗ[R] M) (x : FiniteAdelicGL₁₁ D) : M →ₗ[R] M :=
  if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ Aop else 0

section defs
variable (W0 : BasicWeightData D) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]

def actOf (x : FiniteModelOperatorIndex₂ D n) (t : FiniteAdelicGL₁₁ D) (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R) :
    FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R :=
  match x with
  | Sum.inl _ => dct (LevelSubgroup D n cc) ρ t LinearMap.id
  | Sum.inr (Sum.inl w) => dct (LevelSubgroup D n cc) ρ t (z w)
  | Sum.inr (Sum.inr _) => mact

def OpProp (x : FiniteModelOperatorIndex₂ D n) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ) : Prop :=
  match x with
  | Sum.inl (w, j) => IsTop D (LevelSubgroup D n cc) ρ w.1 (j.val + 1) ψ
  | Sum.inr (Sum.inl w) => IsUpOperator D (LevelSubgroup D n cc) ρ w.1 (πU w) (z w) ψ
  | Sum.inr (Sum.inr (Sum.inl (w, i))) => IsPositiveDiagonalOperator D (LevelSubgroup D n cc) ρ w.1 i.val mact ψ
  | Sum.inr (Sum.inr (Sum.inr (w, i))) => IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) ρ w.1 i.val mact ψ
end defs

def GoodT (x : FiniteModelOperatorIndex₂ D n) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D) : Prop :=
  match x with
  | Sum.inl (w, j) => ∃ π, IsUnif π ∧ IsLocAt D w.1 (Matrix.diagonal fun k => if k.val < j.val + 1 then π else 1) t
  | Sum.inr (Sum.inl w) => IsLocAt D w.1
      (Matrix.diagonal fun k => if k = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) t
  | Sum.inr (Sum.inr (Sum.inl (w, i))) => ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
      PlaceLiesAbove w.1 (D.q j n) ∧ (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) ∧
      IsLocAt D w.1 (Matrix.diagonal fun j' : Fin D.N => if j'.val < i.val then
        (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t
  | Sum.inr (Sum.inr (Sum.inr (w, i))) => ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
      PlaceLiesAbove w.1 (D.q j n) ∧ (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) ∧
      IsLocAt D w.1 (Matrix.diagonal fun j' : Fin D.N => if j'.val < B.b + 1 + i.val then
        (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t

theorem fits (W0 : BasicWeightData D) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R] (x : FiniteModelOperatorIndex₂ D n)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D))
    (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ)
    (hG : GoodT x πU t) (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hU : ∀ y ∈ Rs, y * t⁻¹ ∈ LevelSubgroup D n cc)
    (hψ : OpProp W0 cc x πU ρ z mact ψ) :
    ∀ F g, (Rep.fn D ψ F).1 g = ∑ y ∈ Rs, actOf W0 cc x t ρ z mact y (F.1 (g * y)) := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · obtain ⟨π, hπ, ht⟩ := hG
    exact hψ π hπ t ht Rs hR hU
  · exact hψ.2 t hG Rs hR hU
  · obtain ⟨j, e, hov, he, ht⟩ := hG
    exact hψ.2 n j hov e he t ht Rs hR
  · obtain ⟨j, e, hov, he, ht⟩ := hG
    exact hψ.2 n j hov e he t ht Rs hR

theorem goodEx (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπU : ∀ w, IsUnif (D := D) (πU w))
    (x : FiniteModelOperatorIndex₂ D n) : ∃ t, GoodT x πU t := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif w.1
    have he : ∀ k : Fin D.N, (if k.val < j.val + 1 then π else 1) ≠ 0 := fun k => by
      split_ifs
      · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
      · exact one_ne_zero
    obtain ⟨t, ht⟩ := ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he)
    exact ⟨t, π, hπ, ht⟩
  · have he : ∀ k : Fin D.N, (if k = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) ≠ 0 := fun k => by
      split_ifs
      · exact one_ne_zero
      · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπU w)
      · exact inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπU w))
    obtain ⟨t, ht⟩ := ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he)
    exact ⟨t, ht⟩
  all_goals
    obtain ⟨v, hv, hov⟩ := w.2
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split at hv
    · exact hv.elim
    obtain ⟨j, rfl⟩ := hv
    obtain ⟨e, hee⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w.1 hov).1
    have hu : D.unif j n ≠ 0 := fun h0 => by
      have := D.hunif j n
      rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    have he0 : e (D.unif j n) ≠ 0 := (map_ne_zero e).2 hu
    refine ⟨_, ⟨j, e, hov, hee, (ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ fun k => ?_)).choose_spec⟩⟩
    split_ifs
    · exact he0
    · exact inv_ne_zero he0
    · exact one_ne_zero

section bc
variable (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
  (φR : f.range →+* R)
  (hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)

theorem coeffChangeModule_dct (ρA : Representation f.range (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) f.range))
    (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (hρ : ∀ u X, coeffChangeModule W0 f φR hφ (ρA u X) = ρR u (coeffChangeModule W0 f φR hφ X))
    (AA : MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (AR : MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hA : ∀ X, coeffChangeModule W0 f φR hφ (AA X) = AR (coeffChangeModule W0 f φR hφ X)) (t x : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (dct (LevelSubgroup D n cc) ρA t AA x X) = dct (LevelSubgroup D n cc) ρR t AR x (coeffChangeModule W0 f φR hφ X) := by
  unfold dct
  split_ifs with h
  · simp only [LinearMap.comp_apply]
    rw [hρ, hA]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coeffChangeModule_zero]

theorem coeffChangeModule_actOf (x : FiniteModelOperatorIndex₂ D n) (t : FiniteAdelicGL₁₁ D)
    (ρA : Representation f.range (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) f.range))
    (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (hρ : ∀ u X, coeffChangeModule W0 f φR hφ (ρA u X) = ρR u (coeffChangeModule W0 f φR hφ X))
    (zA : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (zR : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hz : ∀ w X, coeffChangeModule W0 f φR hφ (zA w X) = zR w (coeffChangeModule W0 f φR hφ X))
    (mA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range)
    (mR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hm : ∀ y X, coeffChangeModule W0 f φR hφ (mA y X) = mR y (coeffChangeModule W0 f φR hφ X)) (y : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (actOf W0 cc x t ρA zA mA y X) = actOf W0 cc x t ρR zR mR y (coeffChangeModule W0 f φR hφ X) := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · exact coeffChangeModule_dct W0 f cc φR hφ ρA ρR hρ _ _ (fun _ => rfl) t y X
  · exact coeffChangeModule_dct W0 f cc φR hφ ρA ρR hρ _ _ (hz w) t y X
  · exact hm y X
  · exact hm y X

theorem coeffChangeModule_zRg (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (zRg D c W0 f.range w π X) = zRg D c W0 R w π (coeffChangeModule W0 f φR hφ X) := by
  unfold zRg
  split_ifs with h
  · exact coeffChangeModule_scAct W0 f φR hφ _ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coeffChangeModule_zero]

def monoidActionOverRange (x : FiniteAdelicGL₁₁ D) : MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range :=
  f.rangeRestrict (monoidActionScalar D c n x) • scAct D (DescendedBasicLattice c W0) f.range 1 (pPart D x)

theorem coeffChangeModule_monoidActionOverRange (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hm : ∀ x, mact x = φR (f.rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x))
    (x : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) f.range) :
    coeffChangeModule W0 f φR hφ (monoidActionOverRange W0 f x X) = mact x (coeffChangeModule W0 f φR hφ X) := by
  rw [hm]
  simp only [monoidActionOverRange, LinearMap.smul_apply]
  rw [coeffChangeModule_smul, coeffChangeModule_scAct]
end bc

theorem zMa_eq (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    normalizedActionOnCoefficients D c W0 n 𝔞 w π = zRg D c W0 (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) w π := rfl

theorem positiveMonoidAction_eq (W0 : BasicWeightData D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal f.range) (m : ℕ) (x : FiniteAdelicGL₁₁ D) :
    positiveMonoidAction D c W0 n (aG f I m) x =
      rangeToQuotientHom f I m (f.rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aG f I m) 1 (pPart D x) := by
  rw [rangeToQuotientHom_rangeRestrict]; rfl

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange

