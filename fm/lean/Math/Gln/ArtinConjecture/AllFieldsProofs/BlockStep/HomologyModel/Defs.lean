import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

abbrev V₀ (C : Ctx F W) (𝔯 : Rings p W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) : C.StageRepresentationFamily n M 𝔯 :=
  fun i : StageIndex₂ => 𝔫.basic (𝔯.R i.1) (C.D.lev C.S i.2) (Unit →₀ 𝔯.R i.1)

abbrev cx (C : Ctx F W) {𝔯 : Rings p W} {A : Type} [CommRing A] (f : 𝔯.Λ →+* A) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)
    (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) : CyclicPatchedModules.Cx A :=
  (C.low f B δ).obj (V₀ C 𝔯 𝔫)

def blk {A : Type} [CommRing A] {h : ℕ} (deg : Fin h → ℤ) (i : ℤ) : (Fin h → A) →ₗ[A] (Fin h → A) :=
  Matrix.toLin' (Matrix.diagonal fun u => if deg u = i then 1 else 0)

def IsRep (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)
    (y : Datum n (StageRingProduct 𝔯'.R) C.S) {h : ℕ} (Z : ZetaOperators h F 𝔯'.Λ) (c : 𝔯'.Λ) : Prop :=
  ∃ deg : Fin h → ℤ, (∀ (T : F.Lev) (u w : Fin h), deg u ≠ deg w → Z T u w = 0) ∧
  ∀ (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯) (A : Type) [CommRing A] (f : 𝔯.Λ →+* A) (𝔟 : Ideal A), (∀ a, f' a = 0 → f (φ.f a) ∈ 𝔟) →
    ∃ (s : ∀ i, (cx C f 𝔫 (y.map φ.sq).δ).X i →ₗ[A] (Fin h → A)) (t : ∀ i, (Fin h → A) →ₗ[A] (cx C f 𝔫 (y.map φ.sq).δ).X i),
      (∀ i, blk deg i ∘ₗ s i = s i) ∧ (∀ i, t i ∘ₗ blk deg i = t i) ∧
      (∀ i, s (i + 1) ∘ₗ ((cx C f 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, ((cx C f 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∘ₗ t i ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, s i ∘ₗ t i - f (φ.f c) • blk deg i ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      (∀ i, ∃ (e : 𝔯'.Λ) (a : (cx C f 𝔫 (y.map φ.sq).δ).X i →ₗ[A] (cx C f 𝔫 (y.map φ.sq).δ).X (i - 1))
          (b : (cx C f 𝔫 (y.map φ.sq).δ).X (i + 1) →ₗ[A] (cx C f 𝔫 (y.map φ.sq).δ).X i), f' e ≠ 0 ∧
        t i ∘ₗ s i - f (φ.f e) • LinearMap.id - ((cx C f 𝔫 (y.map φ.sq).δ).d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ ((cx C f 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔟 • (⊤ : Submodule A _)) ∧
      ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ l : ClassGroupModTorsion T → 𝔯.Λ, CyclicPatchedModules.IsLetter l → ∀ i,
        s i ∘ₗ ((C.katzLetterEndomorphism f B (y.map φ.sq).δ (V₀ C 𝔯 𝔫) l).f i).hom ∘ₗ t i
          - Matrix.toLin' ((Z T).map fun μ => f (CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) l)) ∘ₗ blk deg i
          ∈ 𝔟 • (⊤ : Submodule A _)

abbrev stageComplex (C : Ctx F W) (𝔯 : Rings p W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) : ArtinAllFields.OperatorCalculus.Cx (StageRingProduct 𝔯.R) :=
  ArtinAllFields.OperatorCalculus.pi ((Functor.pi fun i : StageIndex₂ => lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).obj (V₀ C 𝔯 𝔫))

abbrev opSt (C : Ctx F W) (𝔯 : Rings p W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (T : C.D.Ops n C.S 𝔯.R) :
    stageComplex C 𝔯 𝔫 δ ⟶ stageComplex C 𝔯 𝔫 δ :=
  ArtinAllFields.OperatorCalculus.piMap ((NatTrans.pi fun i : StageIndex₂ => (T i).nat _ _ :
    Functor.pi (fun i : StageIndex₂ => lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)) ⟶ _).app (V₀ C 𝔯 𝔫))

def IsRepSt (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)
    (y : Datum n (StageRingProduct 𝔯'.R) C.S) {h : ℕ} (Z : ZetaOperators h F 𝔯'.Λ) (c : StageRingProduct 𝔯'.R) : Prop :=
  ∃ deg : Fin h → ℤ, (∀ (T : F.Lev) (u w : Fin h), deg u ≠ deg w → Z T u w = 0) ∧
  ∀ (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯) (𝔞 : Ideal (StageRingProduct 𝔯.R)), (∀ a, f' (𝔯'.x a) = 0 → φ.sq a ∈ 𝔞) →
    ∃ (s : ∀ i, (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R))
      (t : ∀ i, (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i),
      (∀ i, blk deg i ∘ₗ s i = s i) ∧ (∀ i, t i ∘ₗ blk deg i = t i) ∧
      (∀ i, s (i + 1) ∘ₗ ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∘ₗ t i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, s i ∘ₗ t i - φ.sq c • blk deg i ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      (∀ i, ∃ (e : StageRingProduct 𝔯'.R) (a : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X (i - 1))
          (b : (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X (i + 1) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).X i), f' (𝔯'.x e) ≠ 0 ∧
        t i ∘ₗ s i - φ.sq e • LinearMap.id - ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d (i - 1) i).hom ∘ₗ a
          - b ∘ₗ ((stageComplex C 𝔯 𝔫 (y.map φ.sq).δ).d i (i + 1)).hom ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)) ∧
      ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ l : ClassGroupModTorsion T → 𝔯.Λ, CyclicPatchedModules.IsLetter l → ∃ Ml : Matrix (Fin h) (Fin h) (StageRingProduct 𝔯.R),
        Ml.map 𝔯.x = (Z T).map (fun μ => CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) l) ∧ ∀ i,
        s i ∘ₗ ((opSt C 𝔯 𝔫 (y.map φ.sq).δ (C.katz 𝔯 n l)).f i).hom ∘ₗ t i - Matrix.toLin' Ml ∘ₗ blk deg i
          ∈ 𝔞 • (⊤ : Submodule (StageRingProduct 𝔯.R) _)

end ArtinAllFieldsProofs.StageRingChange
