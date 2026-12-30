import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.LocalHeckeAction
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.BlockPermutationLemmas
section conv
variable {G : Type} [Group G] {R : Type} [CommRing R]
def cosetConvolution₂ (U : Subgroup G) (f g : G → R) (y : G) : R :=
  ∑ᶠ h : G ⧸ U, f (Quotient.out h) * g ((Quotient.out h)⁻¹ * y)
def setIndicatorFun (S : Set G) : G → R := fun y => if y ∈ S then 1 else 0
def doubleCosetSet₅ (U : Subgroup G) (t : G) : Set G := {y | ∃ u ∈ U, ∃ u' ∈ U, y = u * t * u'}
inductive InGeneratedHeckeAlgebra (U : Subgroup G) (gens : Set (G → R)) : (G → R) → Prop
  | gen {f : G → R} : f ∈ gens → InGeneratedHeckeAlgebra U gens f
  | one : InGeneratedHeckeAlgebra U gens (setIndicatorFun (U : Set G))
  | zero : InGeneratedHeckeAlgebra U gens 0
  | add {f g : G → R} : InGeneratedHeckeAlgebra U gens f → InGeneratedHeckeAlgebra U gens g → InGeneratedHeckeAlgebra U gens (f + g)
  | zsmul (z : ℤ) {f : G → R} : InGeneratedHeckeAlgebra U gens f → InGeneratedHeckeAlgebra U gens (z • f)
  | conv {f g : G → R} : InGeneratedHeckeAlgebra U gens f → InGeneratedHeckeAlgebra U gens g → InGeneratedHeckeAlgebra U gens (cosetConvolution₂ U f g)
end conv

section data
variable {B : Base} (D : Datum B)
def LocPos (w : RamanujanSelberg.Pl D.K) (k : ℕ) (t : FiniteAdelicGL₁₁ D) : Prop :=
  ∃ (n' : ℕ) (j : Fin D.r), PlaceLiesAbove w (D.q j n') ∧ ∃ (e : (D.q j n').adicCompletion D.F →+* w.adicCompletion D.K),
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
    IsLocAt D w (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
      (if Str D w then e (D.unif j n') else (e (D.unif j n'))⁻¹) else 1) t
def tPos (w : RamanujanSelberg.Pl D.K) (k : ℕ) : FiniteAdelicGL₁₁ D := Classical.epsilon (LocPos D w k)
variable (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (cc : ℕ)
def convolutionAlgebraGenerators : Set (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) :=
  {f | (∃ (w : AuxiliaryLevelPlace D n) (k : ℕ) (t : FiniteAdelicGL₁₁ D), LocPos D w.1 k t ∧ f = setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t)) ∨
    f = setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))}
def heckeGeneratorIndicator : BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b → FiniteAdelicGL₁₁ D → Rb D c n 𝔞
  | (w, Sum.inl j) => setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (j.val + 1)))
  | (w, Sum.inr j) => setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (tPos D w.1 (B.b + 1 + (j.val + 1))))
def evF (F : List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞 :=
  (F.map fun t => t.1 • (t.2.map (heckeGeneratorIndicator D c n 𝔞 cc)).foldr (cosetConvolution₂ (LevelSubgroup D n cc)) (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)))).sum
end data

def ConvOpR : Prop := ForAllLevelComparisonData fun {B} D c W0 n 𝔞 cc _ _ _ _ _ =>
  (∀ (w : AuxiliaryLevelPlace D n) (k : ℕ), ∃ t, LocPos D w.1 k t) ∧
  ∃ Top : (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc,
    Top (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = 𝟙 _ ∧
    (∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g →
      Top (f + g) = Top f + Top g ∧ Top (cosetConvolution₂ (LevelSubgroup D n cc) f g) = Top g ≫ Top f) ∧
    (∀ (z : ℤ) f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → Top (z • f) = z • Top f) ∧
    (∀ (w : AuxiliaryLevelPlace D n) (k : ℕ) (t : FiniteAdelicGL₁₁ D) ψ, LocPos D w.1 k t →
      IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) t (positiveMonoidAction D c W0 n (bI D c n 𝔞)) ψ →
      Top (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t)) = ψ) ∧
    (∀ ψ, IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψ → Top (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = ψ)

def ConvolutionIdentityAtQOne : Prop := ForAllLevelComparisonData fun {B} D c _ n 𝔞 cc _ _ _ _ _ =>
  ∀ (K : ℕ) (F G : Fin K → List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)), VanishesOffBlockPerms F G →
    ∑ k, cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k)) (cosetConvolution₂ (LevelSubgroup D n cc) (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)))
      (evF D c n 𝔞 cc (G k))) = ∑ k, cosetConvolution₂ (LevelSubgroup D n cc) (evF D c n 𝔞 cc (F k)) (evF D c n 𝔞 cc (G k))


def LocalHeckeIdentityOfConvolution : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → ConvOpR → ConvolutionIdentityAtQOne → LocalHeckeResCorIdentity
end ArtinGalois.Fam
