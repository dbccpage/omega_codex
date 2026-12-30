import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AbelianCuspForms (AbelianVariety specAlong)
open Jacobians (Point mapPoint IsJacobian)

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

def IsAlbanese {C : Over (Spec (.of K))} (J : AbelianVariety K) (δ : C ⊗ C ⟶ J.X) : Prop :=
  lift (𝟙 _) (𝟙 _) ≫ δ = 1 ∧
    ∀ (A : AbelianVariety K) (φ : C ⊗ C ⟶ A.X), lift (𝟙 _) (𝟙 _) ≫ φ = 1 →
      ∃! h : J.X ⟶ A.X, IsMonHom h ∧ δ ≫ h = φ

def LiesOverMap {C Z : Over (Spec (.of K))} {C' Z' : Over (Spec (.of L))} (p : C'.left ⟶ C.left)
    (q : Z'.left ⟶ Z.left) (f' : C' ⊗ C' ⟶ Z') (f : C ⊗ C ⟶ Z) : Prop :=
  ∀ (T : Scheme) (t' : T ⟶ Spec (.of L)) (t : T ⟶ Spec (.of K)) (x' y' : Over.mk t' ⟶ C')
    (x y : Over.mk t ⟶ C), x.left = x'.left ≫ p → y.left = y'.left ≫ p →
    (lift x y ≫ f).left = (lift x' y' ≫ f').left ≫ q

end

def Rigidity : Prop :=
  ∀ (K : Type) [Field K] (C : Over (Spec (.of K))) [IsProper C.hom] [GeometricallyIntegral C.hom]
    (A : AbelianVariety K) (φ : C ⊗ C ⟶ A.X), (𝟙_ _ ⟶ C) → lift (𝟙 _) (𝟙 _) ≫ φ = 1 →
    ∃ β : C ⟶ A.X, φ = (fst C C ≫ β) / (snd C C ≫ β)

def EffectiveDescent : Prop :=
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (A : AbelianVariety L) (u : (L ≃ₐ[K] L) → (A.X.left ⟶ A.X.left)), u 1 = 𝟙 _ →
    (∀ s t, u (s * t) = u s ≫ u t) →
    (∀ s, u s ≫ A.X.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom (s : L →+* L))) →
    ∃ (Z : Over (Spec (.of K))) (q : A.X.left ⟶ Z.left),
      IsPullback q A.X.hom Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧ ∀ s, u s ≫ q = q

def AlbaneseDescent : Prop :=
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (C : Over (Spec (.of K))) (C' : Over (Spec (.of L))) (p : C'.left ⟶ C.left)
    (J' : AbelianVariety L) (δ' : C' ⊗ C' ⟶ J'.X),
    IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) → IsAlbanese J' δ' →
    ∃ (J : AbelianVariety K) (δ : C ⊗ C ⟶ J.X) (q : J'.X.left ⟶ J.X.left), IsAlbanese J δ ∧
      IsPullback q J'.X.hom J.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧
      LiesOverMap q q μ[J'.X] μ[J.X] ∧ LiesOverMap p q δ' δ

def AbelJacobi : Prop :=
  ∀ (K k F₀ F : Type) [Field K] [NumberField K] [Field k] [Field F₀] [Field F] [Algebra K k]
    [IsAlgClosure K k] [Algebra K F₀] [Algebra K F] [Algebra k F] [Algebra F₀ F]
    [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra.IsPushout K k F₀ F] (C : SmoothCurve K)
    [IsProper C.X.hom] (x : specAlong (algebraMap K F₀) ⟶ C.X), IsPreimmersion x.left →
    IsDominant x.left → ProPGrothendieck.FW.Fn K F₀ → ProPGrothendieck.FW.Fn k F →
    ∃ (J : AbelianVariety K) (α : Point J F) (a : ProPGrothendieck.FW.Pl k F → Point J k),
      C.HasJacobian J ∧ IsJacobian J α a ∧ ∀ (g : k ≃ₐ[K] k) (s : F ≃ₐ[K] F),
        (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) →
        (∀ z, s (algebraMap F₀ F z) = algebraMap F₀ F z) →
        ∃ c, mapPoint J s.toAlgHom α = α * mapPoint J (IsScalarTower.toAlgHom K k F) c

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
