import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words
import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix AnabelianReciprocityLaw Family

section
variable {p : ℕ} [Fact p.Prime]

structure IsJacobian {F : Type} [Field F] [Algebra ℂ F] {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)
    (b : (Fin (g + g) → ℚ_[p]) →+ ProPGrothendieck.FW.To ℂ F) : Prop where
  isPeriodMatrix : IsPeriodMatrix Ω
  ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1
  range : ∀ x (n : ℕ), p ^ n • x = 0 → x ∈ b.range
  exists_isHom : ∀ s : F ≃ₐ[ℂ] F, ∃ φ, IsHom Ω Ω φ ∧
    (∀ v, ProPGrothendieck.FW.Ph s.symm.toRingEquiv.toRingHom (b v) (b (φ.map Int.cast *ᵥ v))) ∧
    (2 ≤ g → IsOfFinOrder s →
      (∀ (V : ProPGrothendieck.FW.Pl ℂ F) (n : ℕ), (∀ x, (s ^ n) x ∈ V.1 ↔ x ∈ V.1) → s ^ n = 1) →
      ∀ ζ : ℂ, ζ ^ orderOf s = 1 → IsLieEigenvalue Ω φ ζ)
  exists_isTateMatrix : ∀ᶠ s in globalGalois F, ∀ σ : ℂ ≃+* ℂ,
    (∀ c, s (algebraMap ℂ F c) = algebraMap ℂ F (σ c)) → ∃ γ, IsTateMatrix (l := p) σ Ω Ω γ ∧
      ∀ v, ProPGrothendieck.FW.Ph s.symm.toRingHom (b v) (b (γ.map PadicInt.Coe.ringHom *ᵥ v))
  isDefinedOver : ∀ (S : Set ℂ) (G : Subgroup (ℂ ≃+* ℂ)), S.Countable →
    G.relIndex (fixingSubgroup (ℂ ≃+* ℂ) S) ≠ 0 →
    (∀ σ ∈ G, ∃ s : F ≃+* F, ∀ c, s (algebraMap ℂ F c) = algebraMap ℂ F (σ c)) → IsDefinedOver S Ω

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V]
  (R : (k ≃+* k) → Module.End (PadicAlgCl p) V)

def IsTateSubrepresentation : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : AlgebraicClosure L →+* k)
    (A : AbelianCuspForms.AbelianVariety L) (T : AbelianCuspForms.Tate p A)
    (i : V →ₗ[PadicAlgCl p] Fin T.N → PadicAlgCl p), A.Simple ∧ Function.Injective i ∧
    ∀ᶠ σ in globalGalois k, ∃ s : GaloisGroup L, (∀ y, ι (s y) = σ (ι y)) ∧
      ∀ v, i (R σ v) = (T.ρ s).val.map (algebraMap _ _) *ᵥ i v

def IsTateSubquotient (κ : k ≃+* ℂ) : Prop :=
  ∃ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Submodule (PadicAlgCl p) (Fin (g + g) → PadicAlgCl p))
    (π : (Fin (g + g) → PadicAlgCl p) →ₗ[PadicAlgCl p] V), IsPeriodMatrix Ω ∧ IsDefinedOver ∅ Ω ∧
    W.map π = ⊤ ∧ ∀ᶠ σ in globalGalois k, ∃ γ, IsTateMatrix (l := p) (κ.symm.trans (σ.trans κ)) Ω Ω γ ∧
      ∀ x ∈ W, extend γ *ᵥ x ∈ W ∧ π (extend γ *ᵥ x) = R σ (π x)

end

variable (p : ℕ) [Fact p.Prime]

def JacobiansExist : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℂ F], ProPGrothendieck.FW.Fn ℂ F → ∃ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (b : (Fin (g + g) → ℚ_[p]) →+ ProPGrothendieck.FW.To ℂ F), IsJacobian Ω b

def CurveMembersAreEigenspaces : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (k : Type) [Field k] (κ : k ≃+* ℂ) (C : Curve p k P)
    (t : Character p P), IsProSurfaceGroup p g P → 2 ≤ g → IsOpen (t.ker : Set P) → t ≠ 1 →
    ∃ A : Eigenspace κ.toRingHom C.constants fun σ => memberAction t (C.aut σ), A.IsOfPrymType

def GlobalMembersAreAbelian : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (K : Type) [Field K] [NumberField K] (X : Extension K)
    (m : Marking X P) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : (PadicAlgCl p ≃+* PadicAlgCl p) → MulAut P) (t : Character p P),
    IsProSurfaceGroup p g P → IsGeometricMarking p m → m.Induces ι (globalGalois _) Ψ →
    IsOpen (t.ker : Set P) → 1 < Module.finrank (PadicAlgCl p) (Member t) →
    ActsIrreducibly t (globalGalois _) Ψ → IsTateSubrepresentation fun σ => memberAction t (Ψ σ)

def Uniformisation : Prop :=
  ∀ (k : Type) [Field k] (κ : k ≃+* ℂ) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V]
    (R : (k ≃+* k) → Module.End (PadicAlgCl p) V), IsTateSubrepresentation R → IsTateSubquotient R κ

def SubquotientsAreEigenspaces : Prop :=
  ∀ (k : Type) [Field k] (κ : k ≃+* ℂ) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V]
    [Nontrivial V] (R : (k ≃+* k) → Module.End (PadicAlgCl p) V),
    (∀ S ∈ globalGalois k, Submodule.span (PadicAlgCl p) (R '' S) = ⊤) → IsTateSubquotient R κ →
    Nonempty (Eigenspace κ.toRingHom ∅ R)

def EigenspacesAreParts : Prop :=
  ∀ (k : Type) [Field k] (κ : k ≃+* ℂ) (S : Set k) (V : Type) [AddCommGroup V]
    [Module (PadicAlgCl p) V] [Nontrivial V] (R : (k ≃+* k) → Module.End (PadicAlgCl p) V), S.Finite →
    ∀ A : Eigenspace κ.toRingHom S R, ∃ B : Part κ.toRingHom S R, A.IsOfPrymType → B.IsOfPrymType

def ChangeOfEmbedding : Prop :=
  ∀ (j : PadicAlgCl p →+* ℂ) (S : Set (PadicAlgCl p)) (V : Type) [AddCommGroup V]
    [Module (PadicAlgCl p) V] (R : (PadicAlgCl p ≃+* PadicAlgCl p) → Module.End (PadicAlgCl p) V),
    S.Finite → ∃ κ : PadicAlgCl p ≃+* ℂ, ∀ A : Part κ.toRingHom S R, ∃ B : Part j S R,
      A.IsOfPrymType → B.IsOfPrymType

end MainClauses.AnabelianReciprocity.ProP.Motives
