import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory NumberField Matrix

structure SmoothCurve (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [smooth : SmoothOfRelativeDimension 1 X.hom]
  [separated : IsSeparated X.hom]
  [quasiCompact : QuasiCompact X.hom]
  [connected : GeometricallyConnected X.hom]

variable {K : Type} [Field K]

namespace SmoothCurve
attribute [instance] smooth separated quasiCompact connected

structure Completion (C : SmoothCurve K) where
  curve : SmoothCurve K
  j : C.X ⟶ curve.X
  [isProper : IsProper curve.X.hom]
  [isOpenImmersion : IsOpenImmersion j.left]

attribute [instance] Completion.isProper Completion.isOpenImmersion

def Completion.HasType {C : SmoothCurve K} (P : C.Completion) (g n : ℕ) : Prop :=
  SectionsAndComplements.genus P.curve.X = g ∧ (Set.range fun x : SectionsAndComplements.GeomPoint C.X => x ≫ P.j)ᶜ.encard = n

open MonObj in
def HasJacobian (C : SmoothCurve K) (J : AbelianCuspForms.AbelianVariety K) : Prop :=
  ∃ δ : C.X ⊗ C.X ⟶ J.X, lift (𝟙 _) (𝟙 _) ≫ δ = 1 ∧
    ∀ (A : AbelianCuspForms.AbelianVariety K) (φ : C.X ⊗ C.X ⟶ A.X), lift (𝟙 _) (𝟙 _) ≫ φ = 1 →
      ∃! h : J.X ⟶ A.X, IsMonHom h ∧ δ ≫ h = φ

end SmoothCurve

structure Extension.Identification (X : Extension K) (C : SmoothCurve K) where
  ξ : SectionsAndComplements.GeomPoint C.X
  f : SectionsAndComplements.EtaleFundamentalGroup ξ ≃ₜ* X.E
  above : ∀ γ : SectionsAndComplements.EtaleFundamentalGroup ξ, SectionsAndComplements.Above γ (X.proj (f γ))
  cuspGroups : SetLike.coe '' X.cuspGroups = Set.image f '' cuspidalInertia ξ

def Extension.Identification.IsCover {X : Extension K} {C : SmoothCurve K} (I : X.Identification C)
    (Y : X.Level) (D : SmoothCurve Y.L) : Prop :=
  ∃ (π : D.X.left ⟶ C.X.left) (h : IsFinite π ∧ Etale π) (y : (SectionsAndComplements.fibre I.ξ).obj ⟨.mk π, h⟩),
    π ≫ C.X.hom = D.X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Y.L)) ∧
    SectionsAndComplements.pt y ≫ D.X.hom = Spec.map (CommRingCat.ofHom (Y.τ.toRingHom.comp (algebraMap Y.L _))) ∧
    ∀ γ : SectionsAndComplements.EtaleFundamentalGroup I.ξ, γ.hom.app _ y = y ↔ I.f γ ∈ Y.R

variable (K) in
structure ComplementsOver [NumberField K] : Prop where
  isCurve_iff : ∀ X : Extension K, X.IsCurve ↔ ∃ C, Nonempty (X.Identification C)
  completion : ∀ C : SmoothCurve K,
    Nonempty (SectionsAndComplements.GeomPoint C.X) ∧ ∃ (P : C.Completion) (g n : ℕ), P.HasType g n
  extension : ∀ (C : SmoothCurve K) (ξ : SectionsAndComplements.GeomPoint C.X),
    ∃ (X : Extension K) (I : X.Identification C), I.ξ = ξ
  type : ∀ (X : Extension K) (C : SmoothCurve K) (P : C.Completion) (g n : ℕ), X.Identification C →
    (X.HasType g n ↔ P.HasType g n)
  hyperbolic : ∀ (X : Extension K) (C : SmoothCurve K) (P : C.Completion) (g n : ℕ),
    X.Identification C → P.HasType g n → (X.IsHyperbolic ↔ 2 < 2 * g + n)
  unique : ∀ (X : Extension K) (C C' : SmoothCurve K), X.IsHyperbolic → X.Identification C →
    X.Identification C' → Nonempty (C.X ≅ C'.X)
  cover : ∀ (X : Extension K) (C : SmoothCurve K) (I : X.Identification C) (Y : X.Level),
    ∃ D, I.IsCover Y D
  jacobian : ∀ C : SmoothCurve K, IsProper C.X.hom →
    ∃ J, C.HasJacobian J ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (AbelianCuspForms.Tate ℓ J)
  layerExists : ∀ (X : Extension K) (Y : X.Level) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    Nonempty (Y.Layer ℓ)
  layer : ∀ (X : Extension K) (C : SmoothCurve K) (I : X.Identification C) (Y : X.Level)
    (D : SmoothCurve Y.L) (P : D.Completion) (J : AbelianCuspForms.AbelianVariety Y.L), I.IsCover Y D →
    P.curve.HasJacobian J → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ) (T : AbelianCuspForms.Tate ℓ J),
    ∃ e : (Fin V.N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
      ∀ σ x, e ((V.ρ σ).val *ᵥ x) = (T.ρ σ).val *ᵥ e x
  embedding : ∀ v : Place K, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : AlgebraicClosure K →+* ℂ_[ℓ]),
    ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖ι (algebraMap K _ (x : K))‖ < 1
  weights : ∀ (X : Extension K) (v : Place K), X.IsHyperbolic →
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (Y : X.Level) (V : Y.Layer ℓ) (ι : AlgebraicClosure Y.L →+* ℂ_[ℓ]),
      (∀ x ∈ v.asIdeal, ‖ι (algebraMap K _ (x : K))‖ < 1) ∧ V.N ≠ 0

def LawComplements : Prop := ∀ (K : Type) [Field K] [NumberField K], ComplementsOver K

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
