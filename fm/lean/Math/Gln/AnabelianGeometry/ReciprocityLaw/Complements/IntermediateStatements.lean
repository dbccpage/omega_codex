import Gln.AnabelianGeometry.ReciprocityLaw.ComplementsStatement
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open CategoryTheory AlgebraicGeometry Matrix Schemes

theorem SmoothCurve.isSmoothCurve {k : Type} [Field k] (C : SmoothCurve k) : IsSmoothCurve C.X :=
  ⟨C.smooth, C.separated, C.quasiCompact, C.connected⟩

abbrev FieldCurve.complete {k : Type} [Field k] (D : FieldCurve k) : FieldCurve k :=
  { D with cusps := ∅, finite := Set.finite_empty }

namespace Complements

def MatchesCusps {k : Type} [Field k] {D D' : FieldCurve k} (e : D.F ≃ₐ[k] D'.F) : Prop :=
  ∀ v : ValuationSubring D'.F, v ≠ ⊤ → (∀ c, algebraMap k D'.F c ∈ v) →
    (v.comap (e : D.F →+* D'.F) ∈ D.cusps ↔ v ∈ D'.cusps)

structure CurvesOver (k : Type) [Field k] : Prop where
  extend : ∀ (C : SmoothCurve k) (D : FieldCurve k) (G : GenericPoint C.X D)
    (Z : Over (Spec (.of k))) [IsProper Z.hom] (β : Spec (.of D.F) ⟶ Z.left),
    β ≫ Z.hom = G.η ≫ C.X.hom → ∃ g : C.X ⟶ Z, G.η ≫ g.left = β
  iso : ∀ (C C' : SmoothCurve k) (D D' : FieldCurve k) (e : D.F ≃ₐ[k] D'.F), GenericPoint C.X D →
    GenericPoint C'.X D' → MatchesCusps e → Nonempty (C.X ≅ C'.X)
  completion : ∀ C : SmoothCurve k, Nonempty C.Completion
  generic : ∀ (C : SmoothCurve k) (P : C.Completion) (D : FieldCurve k) (G : GenericPoint C.X D),
    ∃ G' : GenericPoint P.curve.X D.complete, G'.η = G.η ≫ P.j.left

def ModelUnique : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → ∀ M M' : X.Model K,
    ∃ e : M.C.F ≃ₐ[K] M'.C.F, MatchesCusps e

def CoverExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (C : SmoothCurve K)
    (I : X.Identification C) (Y : X.Level), ∃ D, I.IsCover Y D

def ModelOfCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (C : SmoothCurve K)
    (I : X.Identification C) (Y : X.Level) (D : SmoothCurve Y.L), I.IsCover Y D →
    ∃ M : Y.toExtension.Model Y.L, Nonempty (GenericPoint D.X M.C)

def WeilPairingExists : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : FieldCurve L) (θ : AlgebraicClosure L →+* D.Ω)
    (ℓ N : ℕ) [Fact ℓ.Prime] (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]),
    (∀ x : L, θ (algebraMap L _ x) = algebraMap L _ x) → Reduction.IsHomology D θ ρ →
    ∃ B : Matrix (Fin N) (Fin N) ℚ_[ℓ], B.det ≠ 0 ∧ ∀ σ : GaloisGroup L,
      (ρ σ).valᵀ * B * (ρ σ).val = ((cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) • B

def JacobianOfCurve : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (C : SmoothCurve L), IsProper C.X.hom → ∃ J, C.HasJacobian J

def HomologyIsTate : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (C : SmoothCurve L) [IsProper C.X.hom] (D : FieldCurve L)
    (J : AbelianCuspForms.AbelianVariety L) (θ : AlgebraicClosure L →+* D.Ω) (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]) (T : AbelianCuspForms.Tate ℓ J), GenericPoint C.X D →
    C.HasJacobian J → (∀ x : L, θ (algebraMap L _ x) = algebraMap L _ x) →
    Reduction.IsHomology D θ ρ → ∃ e : (Fin N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
      ∀ σ x, e ((ρ σ).val *ᵥ x) = (T.ρ σ).val *ᵥ e x

end Complements
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
