import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearFormDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Integral
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S T : F.Lev) {O : Type} [CommRing O]

def tor : Subgroup T.LevelClassGroup := (CommGroup.torsion T.LevelClassGroup).topologicalClosure

def ClassGroupModTorsion : Type := T.LevelClassGroup ⧸ tor T
instance : CommGroup (ClassGroupModTorsion T) := inferInstanceAs (CommGroup (_ ⧸ tor T))
instance : TopologicalSpace (ClassGroupModTorsion T) := inferInstanceAs (TopologicalSpace (_ ⧸ tor T))
instance : IsFiniteZpModule p (ClassGroupModTorsion T) := have : IsClosed (tor T : Set T.LevelClassGroup) := Subgroup.isClosed_topologicalClosure _; IsFiniteZpModule.quotient (tor T)

def ClassGroupModTorsion.mk : T.LevelClassGroup →ₜ* ClassGroupModTorsion T := ⟨QuotientGroup.mk' (tor T), continuous_quot_mk⟩
def toG : F.G →ₜ* ClassGroupModTorsion T := (ClassGroupModTorsion.mk T).comp T.toCl
theorem toG_surjective : Function.Surjective (toG T) := (QuotientGroup.mk'_surjective (tor T)).comp (toCl_surjective _ _)
variable {T} in
def ClassGroupModTorsion.out : ClassGroupModTorsion T → F.G := Function.surjInv (toG_surjective T)

structure IsDeepModulus : Prop extends S.DeepLE T where
  inf : ∀ w ∈ T, w ∉ S → ∀ φ : F.G, w.IsFrob F.G φ → toG S φ ≠ 1

structure Name where
  T : F.Lev
  mdl : IsDeepModulus S T
  l : LocallyConstant (ClassGroupModTorsion T) ℤ

variable (O) in
structure DeepModulusLetter [IsLocalRing O] where
  T : F.Lev
  mdl : IsDeepModulus S T
  l : ClassGroupModTorsion T → O
  letter : CyclicPatchedModules.IsLetter l

variable {S} in
def DeepModulusLetter.Polar [IsLocalRing O] (ν : DeepModulusLetter S O) (χ : F.G →* Oˣ) : Prop := ν.T = S ∧ ∀ (g : F.G) (a : S.primes → F.G),
  (p : O) ∣ ∑ J : Finset S.primes, (∏ v ∈ J, -(χ (a v) : O)) * ν.l (toG _ g * ∏ v ∈ J, toG _ (a v))

variable [CA.IsCNL O] [PComplete p O] {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : MatRep F.G ι O) (χ : F.G →* Oˣ)

def xi : Iwasawa O (ClassGroupModTorsion T) := (ρ.twistBy (toG T)).SelmerDeterminant (Iwasawa O (ClassGroupModTorsion T)) E T.set

variable {T} in
def der (μ : Iwasawa O (ClassGroupModTorsion T)) (η : F.G → ZMod p) : O := CyclicPatchedModules.integ μ fun g => (η g.out).val * χ⁻¹ g.out

structure IsPair : Prop where
  char : (p : O) = 0
  rep : ρ.IsRep O S.set
  unip : ∀ g, IsNilpotent ((ρ g - 1).map (IsLocalRing.residue O))
  small : ∀ g, ¬ IsUnit ((χ g : O) - 1)
  level : ∀ g, toG S g = 1 → χ g = 1
  free : ∀ w ∈ S, ∃ g : F.G, ↑g ∈ w.D ∧ (ρ g).charpoly.eval (χ g : O) ≠ 0

structure IsReg (g : F.G) : Prop where
  eps : F.ε g = 1
  inf : toG S g ≠ 1
  sep : ((ρ g).charpoly.map (algebraMap O (FractionRing O))).Separable
  ne : (ρ g).charpoly.eval (χ g : O) ≠ 0

def Simple (𝒰 : Set S.H) : Prop := let L := der χ (xi S ρ)
  L 1 ≠ 0 ∨ L F.σ ≠ 0 ∨ ∃ a ∈ S.U₀ ∩ 𝒰, L (S.kummerClass a) ≠ 0 ∧ ∃ b ∈ S.U₀, L (S.kummerClass a) * L (F.σ * S.kummerClass b) ≠ L (S.kummerClass b) * L (F.σ * S.kummerClass a)

structure IsGood : Prop extends IsDeepModulus S T where
  euler : ∀ w ∈ T, w ∉ S → ∀ φ : F.G, w.IsFrob F.G φ → (ρ φ).charpoly.eval (χ φ : O) ≠ 0

variable {T} in
def Smooth (μ : Iwasawa O (ClassGroupModTorsion T)) : Prop := ∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), der χ μ (fun g => (η (toG T g)).toAdd) ≠ 0

variable (F O h) in
abbrev ZetaOperators : Type := ∀ T : F.Lev, Matrix (Fin h) (Fin h) (Iwasawa O (ClassGroupModTorsion T))

def ZetaOperators.at_ (Z : ZetaOperators h F O) {A : Type} (f : O → A) {T : F.Lev} (l : LocallyConstant (ClassGroupModTorsion T) ℤ) : Matrix (Fin h) (Fin h) A := (Z T).map fun μ => f (integral μ l)

structure IsFibre (Z : ZetaOperators h F O) {k : Type} [Field k] (f : O →+* k) : Prop where
  euler : ∃ ℋ : Set (Matrix (Fin h) (Fin h) k), (∀ a ∈ ℋ, (∀ b ∈ ℋ, Commute a b) ∧ ∀ ν : Name S, Commute a (Z.at_ f ν.l)) ∧
    ∀ T, IsDeepModulus S T → ∀ w ∉ T, IsDeepModulus S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧
      ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (n + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
        Z.at_ f l = ∑ i, (a i).1 * Z.at_ f (l' i)
  mirror : ∀ T, IsDeepModulus S T → ∀ (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (A : Type) [CommRing A] (j : k →+* A) (g : Iwasawa O (ClassGroupModTorsion T) →+* A),
    (∀ c, g (algebraMap O _ c) = j (f c)) → ∃ a b : List (LocallyConstant (ClassGroupModTorsion T) ℤ) → Matrix (Fin h) (Fin h) A, ∀ x y, p - 1 ∣ x.length →
      ((Z T).map (fun μ => g (CyclicPatchedModules.integ (mapCoeff _ (algebraMap O _) μ) fun c => (η c).toAdd.val • of O c)) * (x.map (Z.at_ (j ∘ f))).prod + (Z T).map g * a x) *
        (y.map (Z.at_ (j ∘ f))).prod * (Z T).map g = (Z T).map g * (x.map (Z.at_ (j ∘ f))).prod * b y

end ArtinAllFields.EF.BlockStep₂
