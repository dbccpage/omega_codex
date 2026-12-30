import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter Topology Matrix TensorProduct

variable {p : ℕ} [Fact p.Prime] (P : DeRhamRing p)

section
variable {L : Type} [Field L] {n : ℕ} (r : GaloisGroup L → Matrix (Fin n) (Fin n) (PadicAlgCl p))

def dual (t : GaloisGroup L →ₜ* GL (Fin n) (PadicAlgCl p)) (σ : GaloisGroup L) :
    Matrix (Fin n) (Fin n) (PadicAlgCl p) := (t σ⁻¹).valᵀ

def IsDeRhamEverywhere : Prop :=
  ∀ e : AlgebraicClosure L →+* PadicAlgCl p,
    Submodule.span P.F {d : P.F ⊗[ℚ_[p]] (Fin n → PadicAlgCl p) |
      ∀ (g : LocalGroup p) (σ : GaloisGroup L), (∀ x, e (σ x) = g (e x)) →
        TensorProduct.map (P.galField g).toLinearMap ((r σ).mulVecLin.restrictScalars ℚ_[p]) d = d} = ⊤

def HasWeights (e : AlgebraicClosure L →+* PadicAlgCl p) (h : Multiset ℤ) : Prop :=
  ∃ (x : Module.Basis (Fin n) ℂ_[p] (Fin n → ℂ_[p])) (a : Fin n → ℤ), Finset.univ.val.map a = h ∧
    ∀ᶠ g : LocalGroup p in 𝓝 1, ∃ σ : GaloisGroup L, (∀ y, e (σ y) = g (e y)) ∧ ∀ j,
      (r σ).map (algebraMap _ ℂ_[p]) *ᵥ (fun i => act g (x j i)) =
        (algebraMap ℚ_[p] ℂ_[p] (cyclotomic g))⁻¹ ^ a j • x j

end

def FontaineMazur : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (t : AbelianCuspForms.Rep L p n), AbelianCuspForms.Irreducible t →
    (∀ᶠ v : Place L in cofinite, ∀ σ, IsInertia v σ → t σ = 1) → IsDeRhamEverywhere P (dual t) →
    (∀ e h, HasWeights (dual t) e h → ∀ a ∈ h, a = 0 ∨ a = 1) →
    (∃ U : Subgroup (GaloisGroup L), U.FiniteIndex ∧ ∃ w ≤ 1, ∀ σ ∈ U, (t σ).val =
      ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ (w : ℕ) • 1) ∨ Galois.IsAbelianRep t

def ConstituentsAreDeRham : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (n d : ℕ) (t : AbelianCuspForms.Rep L p n)
    (A : AbelianCuspForms.Pair L (PadicAlgCl p)), AbelianCuspForms.Constituent A.A A.φ d t →
    IsDeRhamEverywhere P (dual t) ∧ ∀ e, ∃ h, HasWeights (dual t) e h ∧ ∀ a ∈ h, a = 0 ∨ a = 1

def SubquotientsAreDeRham : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N n : ℕ) (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p])
    (t : AbelianCuspForms.Rep L p n), (∀ e, P.IsDeRham (localRep ρ e)) →
    Galois.IsSubquotient t (Galois.extend ρ) →
    IsDeRhamEverywhere P (dual t) ∧ ∀ e h, HasWeights (dual t) e h → ∀ a ∈ h, a = 0 ∨ a = 1

def SumsAreDeRham : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N r : ℕ) (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p])
    (A : Fin r → AbelianCuspForms.Pair L (PadicAlgCl p)), AbelianCuspForms.IsSum (Galois.extend ρ) A →
    ∀ e, P.IsDeRham (localRep ρ e)

def HomologyIsSum : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p N : ℕ) [Fact p.Prime]
    (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]), IsCurveHomology ρ →
    ∃ (r : ℕ) (A : Fin r → AbelianCuspForms.Pair L (PadicAlgCl p)), AbelianCuspForms.IsSum (Galois.extend ρ) A

def AbelianOfDeRham : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]),
    (∀ᶠ v in cofinite, UnramifiedAt ρ v) → IsSelfDual ρ → ¬ HasFiniteConstituent ρ →
    (∀ e, P.IsDeRham (localRep ρ e) ∧ ∀ w ≤ 1, weightPart (localRep ρ e) w ≠ ⊥) → IsAbelian ρ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
