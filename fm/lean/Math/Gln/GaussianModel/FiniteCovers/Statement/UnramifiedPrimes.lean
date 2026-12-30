import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms

noncomputable section
namespace FiniteCoverTheory.Statement
open NumberField IsDedekindDomain
open RankTwoForms.Statement (Eigenform)

variable {F : Type} [Field F] [NumberField F]

def IsIrreducible {G : Type} {d : ℕ} (r : G → GL (Fin d) ℂ) : Prop :=
  ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤

def IsDihedral (f : Eigenform F) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra F E), Module.finrank F E = 2 ∧
  ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E))).IsPrime → f.α v + f.β v = 0

def ArtinAtEveryPrime : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 →
  ∃ r : GaloisGroup F →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite ∧ IsIrreducible r ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → HasPolynomial r v (polynomial (satake f) 0 v)

def FiniteAtEveryPrime : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 →
  ∃ G : Subgroup (GL (Fin 2) ℂ), Finite G ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → ∃ g ∈ G, g.1.charpoly = polynomial (satake f) 0 v

def SixSizes : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 → IsDihedral f ∨
  ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → ‖f.α v + f.β v‖ ^ 2 ∈ ({0, 1, 2, 4, (3 + √5) / 2, (3 - √5) / 2} : Set ℝ)

end FiniteCoverTheory.Statement
