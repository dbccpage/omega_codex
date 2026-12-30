import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.TwistedAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGalois.Fam.imageRingAlgebra

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section gen
variable (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)

def modelOperatorSumFormula (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (F : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range) (g : FiniteAdelicGL₁₁ D) : MaW D c (DescendedBasicLattice c W0) (chS f).range :=
  ∑ x ∈ Rs, actA x (F (g * x))

variable {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
  (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
  (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))

def bcF (hρ : ∀ (u : LevelSubgroup D n cc) X, coefficientChangeMap₂ W0 f φR hφ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u X) =
      ρR u (coefficientChangeMap₂ W0 f φR hφ X))
    (F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) : Fu D (LevelSubgroup D n cc) ρR :=
  ⟨fun g => coefficientChangeMap₂ W0 f φR hφ (F.1 g), fun u g => by
    show coefficientChangeMap₂ W0 f φR hφ (F.1 (g * u)) = _
    rw [F.2 u g, hρ]⟩

theorem sum_eq_coefficientChangeMap_modelOperatorSumFormula (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (actR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hact : ∀ x ∈ Rs, ∀ X, coefficientChangeMap₂ W0 f φR hφ (actA x X) = actR x (coefficientChangeMap₂ W0 f φR hφ X))
    (F : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range) (F' : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R)
    (hF : ∀ g, F' g = coefficientChangeMap₂ W0 f φR hφ (F g)) (g : FiniteAdelicGL₁₁ D) :
    ∑ x ∈ Rs, actR x (F' (g * x)) = coefficientChangeMap₂ W0 f φR hφ (modelOperatorSumFormula W0 f Rs actA F g) := by
  unfold modelOperatorSumFormula
  rw [coefficientChangeMap_sum₂]
  exact Finset.sum_congr rfl fun x hx => by rw [hF, hact x hx]

theorem link (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (actR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hact : ∀ x ∈ Rs, ∀ X, coefficientChangeMap₂ W0 f φR hφ (actA x X) = actR x (coefficientChangeMap₂ W0 f φR hφ X))
    (op : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
    (hop : ∀ F g, (Rep.fn D op F).1 g = modelOperatorSumFormula W0 f Rs actA F.1 g)
    (ψR : FuR D (LevelSubgroup D n cc) ρR ⟶ FuR D (LevelSubgroup D n cc) ρR)
    (hψ : ∀ F g, (Rep.fn D ψR F).1 g = ∑ x ∈ Rs, actR x (F.1 (g * x)))
    (y' : Fu D (LevelSubgroup D n cc) ρR) (y : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
    (h : ∀ g, y'.1 g = coefficientChangeMap₂ W0 f φR hφ (y.1 g)) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D ψR y').1 g = coefficientChangeMap₂ W0 f φR hφ ((Rep.fn D op y).1 g) := by
  rw [hψ, hop]
  exact sum_eq_coefficientChangeMap_modelOperatorSumFormula W0 f φR hφ Rs actA actR hact y.1 y'.1 h g

end gen

section quot
variable (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (cc : ℕ)
  (hsep : ∀ X Y : MaW D c (DescendedBasicLattice c W0) (chS f).range,
    (∀ m, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X = coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) Y) → X = Y)
  (hρ : ∀ m (u : LevelSubgroup D n cc) X, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m)
      (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u X) =
      coefficientModuleRep D c W0 n (aI f I m) cc u (coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X))
include hsep hρ

theorem mkOp (Rs : Finset (FiniteAdelicGL₁₁ D))
    (actA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (ψm : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc))
    (actm : ∀ m, FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ aI f I m]
      MaW D c (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m))
    (hact : ∀ m, ∀ x ∈ Rs, ∀ X, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) (actA x X) =
      actm m x (coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X))
    (hψ : ∀ m F g, (Rep.fn D (ψm m) F).1 g = ∑ x ∈ Rs, actm m x (F.1 (g * x))) :
    ∃ op : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)),
      ∀ F g, (Rep.fn D op F).1 g = modelOperatorSumFormula W0 f Rs actA F.1 g := by
  have key : ∀ m (F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) g,
      coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) (modelOperatorSumFormula W0 f Rs actA F.1 g) =
        (Rep.fn D (ψm m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F)).1 g := by
    intro m F g
    rw [hψ]
    exact (sum_eq_coefficientChangeMap_modelOperatorSumFormula W0 f (toLevelQuotient f I m) (hφm f I m) Rs actA (actm m) (hact m) F.1 _ (fun _ => rfl) g).symm
  have hmem : ∀ F : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)),
      modelOperatorSumFormula W0 f Rs actA F.1 ∈ Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) := by
    intro F u g
    refine hsep _ _ fun m => ?_
    rw [key, (Rep.fn D (ψm m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F)).2 u g, hρ, key]
  let L : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) →ₗ[(chS f).range]
      Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) :=
    { toFun := fun F => ⟨modelOperatorSumFormula W0 f Rs actA F.1, hmem F⟩
      map_add' := fun F F' => by
        apply Subtype.ext; funext g
        show modelOperatorSumFormula W0 f Rs actA (F.1 + F'.1) g = modelOperatorSumFormula W0 f Rs actA F.1 g + modelOperatorSumFormula W0 f Rs actA F'.1 g
        unfold modelOperatorSumFormula
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r F => by
        apply Subtype.ext; funext g
        show modelOperatorSumFormula W0 f Rs actA (r • F.1) g = r • modelOperatorSumFormula W0 f Rs actA F.1 g
        unfold modelOperatorSumFormula
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum] }
  refine ⟨Rep.ofHom ⟨L, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)⟩, fun F g => rfl⟩
  show modelOperatorSumFormula W0 f Rs actA (fun g' => F.1 ((iK D γ)⁻¹ * g')) g = modelOperatorSumFormula W0 f Rs actA F.1 ((iK D γ)⁻¹ * g)
  unfold modelOperatorSumFormula
  simp only [mul_assoc]

theorem commOf (op1 op2 : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
    (ψ1 ψ2 : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc))
    (l1 : ∀ m F g, (Rep.fn D (ψ1 m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F)).1 g =
      coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) ((Rep.fn D op1 F).1 g))
    (l2 : ∀ m F g, (Rep.fn D (ψ2 m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F)).1 g =
      coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) ((Rep.fn D op2 F).1 g))
    (hc : ∀ m, ψ1 m ≫ ψ2 m = ψ2 m ≫ ψ1 m) : op1 ≫ op2 = op2 ≫ op1 := by
  have L1 : ∀ m F, bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) (Rep.fn D op1 F) =
      Rep.fn D (ψ1 m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F) :=
    fun m F => Subtype.ext (funext fun g => (l1 m F g).symm)
  have L2 : ∀ m F, bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) (Rep.fn D op2 F) =
      Rep.fn D (ψ2 m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F) :=
    fun m F => Subtype.ext (funext fun g => (l2 m F g).symm)
  refine ArtinGaloisProofs.DoubleCosetLeftReps.hom_eq fun F g => hsep _ _ fun m => ?_
  have e := congrArg (fun ψ => (Rep.fn D ψ (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) F)).1 g) (hc m)
  simp only [ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp] at e ⊢
  change (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) (Rep.fn D op2 (Rep.fn D op1 F))).1 g =
    (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρ m) (Rep.fn D op1 (Rep.fn D op2 F))).1 g
  rw [L2, L1, L1, L2]
  exact e

end quot
end ArtinGaloisProofs.ModelOperatorBaseChange
