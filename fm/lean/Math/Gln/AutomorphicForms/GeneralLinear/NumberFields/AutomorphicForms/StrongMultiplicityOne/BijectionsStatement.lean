import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Statement
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.MultOne
open GeneralLinearForms.Reciprocity

def Parameters {E : Type} [Field E] [NumberField E] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
    (Λ : LanglandsGroupTheory.Labels N E) : Prop :=
  ∀ n ≥ 1, ∃ e : CuspRep E n ≃ ModelCorollaries.Statement.Irreducibles Λ.group n, ∀ π α ρ, π.Has α → (e π = Quot.mk _ ρ ↔ ModelCorollaries.Statement.Corresponds Λ ρ.1 α)

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}
def RepClasses (j : PadicAlgCl ℓ ≃+* ℂ) (P : RealIsobaricSum K → Prop) (Q : Reciprocity.Rep K (PadicAlgCl ℓ) d → Prop) : Prop :=
  ∃ e : Quot (fun x y : Sums K d P => IsSameIsobaricSum x.1.1 y.1.1) ≃ Quot (fun r r' : {r // Arithmetic r ∧ Q r} => Isomorphic r.1 r'.1),
    ∀ x r, e (Quot.mk _ x) = Quot.mk _ r ↔ Matches j r.1 x.1.2

variable (K) in
structure Bijections : Prop where
  systems : ∀ n ≥ 1, ∀ π : CuspRep K n, (∃ α, π.Has α) ∧ ∀ (π' : CuspRep K n) α α', π.Has α → π'.Has α' → (π = π' ↔ α =ᶠ[cofinite] α')
  parameters (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z) :
    LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.IsAbsolute N → Nonempty (LanglandsGroupTheory.Labels N K) ∧ ∀ Λ : LanglandsGroupTheory.Labels N K, Parameters Λ
  galois (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) :
    RepClasses (K := K) (d := d) j (fun Y => Y.r = 1) (fun r => Reciprocity.Irreducible r) ∧ RepClasses (K := K) (d := d) j (fun _ => True) fun r => Semisimple r
end GeneralLinearForms.MultOne
