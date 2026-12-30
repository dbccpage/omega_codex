import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

def Conv {ι : Type*} (𝔉 : Filter ι) (P : ι → Oper n R X S) (G : Oper n R X S) : Prop := ∀ C x, ∀ᶠ t in 𝔉, (P t).ch C x = G.ch C x

def IsSc (T : Oper 1 R X S) (r : R) : Prop := ∀ x, Zeta.mass (R := R) (X := X) (S := S) (T.lin (X.principalSeriesAt R S fun _ => 1) .univ x) = r * Zeta.mass (R := R) (X := X) (S := S) x

variable (p K) in
def wildUnits : Set (Af K)ˣ := {z | part (wild p K)ᶜ z = 1 ∧ IsSUnit ∅ z}

variable (p) in
def centralCharacterGraph (ω : (Af K)ˣ →* Rˣ) : Set ((Af K)ˣ × R) := (fun z => (z, (ω z).val)) '' wildUnits p K

def Lifts (ω : (Af K)ˣ →* Rˣ) (G : Bool → Oper n R X S) : Prop := ∃ T : Oper (n + 1) R X S, ∀ b, ∃ (t : ℕ → BdVal n 1 R X S) (r : ℕ → ℕ → R),
  T.HasBdLoc b (centralCharacterGraph p ω) (centralCharacterGraph p 1) (.map t .atTop) ∧ (∀ M, ∀ a < (t M).1, IsSc ((t M).2.2 a) (r M a)) ∧
    Conv .atTop (fun M => ∑ a ∈ Finset.range (t M).1, r M a • (t M).2.1 a) (G b)

def Factors (ω : (Af K)ˣ →* Rˣ) (𝓟 : Oper n R X S → Oper n R X S → Prop) : Prop :=
  ∀ (A W : Type) [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup W] [Module A W] (φ : R →+* A) (π : Submodule A (GA K n → W)),
    HasCen X S π (Prod.map id φ '' centralCharacterGraph p ω) → ∃ f : Module.End A (Face.low X S π).Ch, IsHom 0 f ∧
      ∀ P Q, 𝓟 P Q → Htpy A 0 ((P.push φ S).lin π ∅) ((Q.push φ S).lin π ∅ ∘ₗ f)

def fl : Bool → Oper n R X S →ₐ[R] Oper n R X S | true => Oper.flip | false => .id _ _

def move (s : Bool) (χ : (Af K)ˣ →* Rˣ) : Oper n R X S →ₐ[R] Oper n R X S := (Oper.twistBy χ).comp (fl s)

end ArtinAllFields.EF.Rat.CompressionRigidity
