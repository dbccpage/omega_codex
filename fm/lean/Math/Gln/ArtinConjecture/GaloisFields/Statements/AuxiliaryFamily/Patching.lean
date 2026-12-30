import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
def PatF : Prop := AllFake fun _ B D _ _ _ 𝓕 L => ∀ X : Family B L 𝓕.HeckeRingScalarExtension, IsFakeZ 𝓕 X → Patched X ∧
  ∀ F : Flip B, D.K.fixingSubgroup ≤ F.k.toSubgroup → IsMixedPlaceSet D F.mixed → PatchedF X F
def PatFN : Prop := FIn → CommensurableTensorLatticeExists → TensoredComplexIsLevel → LocWell → AvatarLocalAgreement → PatF
def HeckeAlgebraFlippable : Prop := AllFake fun _ B D _ _ _ 𝓕 L => ∀ (X : Family B L 𝓕.HeckeRingScalarExtension) (𝒞 : Coeffs B) (F : Flip B), IsFakeZ 𝓕 X →
  D.K.fixingSubgroup ≤ F.k.toSubgroup → IsMixedPlaceSet D F.mixed → (∃ k, X.Flippable 𝒞 F k) ∧ ∃ e : ℕ → 𝓕.HeckeRingScalarExtension, IsBasis X 𝒞 e ∧
    (∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal _ _ X.isLocalRing ^ n) ∧ ∀ i, e i ∈ 𝓕.toW.range
def HeckeFlippableOfLattice : Prop := FIn → CommensurableTensorLatticeExists → LocWell → HeckeAlgebraFlippable
def Z02aZ : Prop := AllFake fun _ B _ _ _ _ 𝓕 L => KatzOp B → OneFormMeasureTheorem B →
  ∃ X : Family B L 𝓕.HeckeRingScalarExtension, IsFakeZ 𝓕 X ∧ X.HasMeasures
def Z02aN : Prop := FamF → PatF → TwEx → LamEx → Dens → Meas → Z02aZ
def Z04T : Prop := AllFake fun _ B D _ _ _ 𝓕 L => ∀ (𝒞 : Coeffs B) (F : Flip B) (X : Family B L 𝓕.HeckeRingScalarExtension), F_norm 𝒞 F →
  FlipOperatorCommensurable F → IsFakeZ 𝓕 X → D.K.fixingSubgroup ≤ F.k.toSubgroup →
  (∀ v ∈ F.mixed, ∀ u : RamanujanSelberg.Pl D.F, v.ideal.under _ = u.asIdeal → u ∉ D.P ∧ ¬ D.nn ≤ u.asIdeal) →
  ∃ (k : _) (Θ : Flipped X 𝒞 F k) (β : Θ.Boundary), (∀ i, Θ.e i ∈ 𝓕.toW.range) ∧ ∀ n, ↑(β.z n) ∈ 𝓕.toW.range
def FlippedFunctionsExist : Prop := AllF fun _ _ _ 𝒞 F _ A _ X k => F_norm 𝒞 F → FlipOperatorCommensurable F → PatchedF X F →
  ∀ e : ℕ → A, IsBasis X 𝒞 e → (∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n) →
    ∃ (s : Sec X 𝒞 F k) (Θ : Flipped X 𝒞 F k) (β : Θ.Boundary), Θ.e = e ∧ β.z = s.z
def Z04TN : Prop := FIn → PatF → HeckeAlgebraFlippable → FlippedFunctionsExist → TwEx → LocWell → AvatarLocalAgreement → Z04T
end ArtinGalois.ZZ
