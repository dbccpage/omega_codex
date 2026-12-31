import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps NuO Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {M Ω L : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Field L] [Algebra L M] [Algebra L Ω]
  [IsScalarTower L M Ω] [IsGalois L Ω] [Normal L M] {res : (Ω ≃ₐ[L] Ω) →* padicAbsGaloisGroup p}

variable (M res) in
structure IsModel : Prop where
  continuous : Continuous res
  isOpen : IsOpen (res.range : Set (padicAbsGaloisGroup p))
  apply_const : ∀ (γ : Ω ≃ₐ[L] Ω) (c : Qb p),
    γ (algebraMap M Ω (algebraMap (Qb p) M c)) = algebraMap M Ω (algebraMap (Qb p) M (res γ c))
  eq_one_iff : ∀ γ, res γ = 1 ↔ ∃ δ : Ω ≃ₐ[M] Ω, δ.restrictScalars L = γ

abbrev IsModel.fields (h : IsModel M res) : FunctionFieldGaloisData :=
  { k := Qb p, M, Ω, L, kp := fun γ c => ⟨_, h.apply_const γ c⟩ }

def FixesPlace (γ : Ω ≃ₐ[L] Ω) (η : Place (Qb p) M) : Prop :=
  ∀ z z' : M, γ (algebraMap M Ω z) = algebraMap M Ω z' → (z ∈ η.1 ↔ z' ∈ η.1)

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
