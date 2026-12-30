import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open Filter Topology Matrix NumberField AnabelianReciprocityLaw ProP.Count

variable {p : ℕ} [Fact p.Prime]

abbrev Automorphism (p : ℕ) [Fact p.Prime] := PadicAlgCl p ≃+* PadicAlgCl p

def InInertia (τ : Automorphism p) : Prop := Isometry τ ∧ ∀ z, ‖z‖ ≤ 1 → ‖τ z - z‖ < 1

section germs
variable {r : ℕ} (ρ : Automorphism p → Mat r (PadicAlgCl p))

def IsBig (τ : Automorphism p) (e : ℕ) : Prop :=
  IsFull (globalGalois _) ρ ∧ ∀ i, 0 < i → i ≤ e → ¬IsLinked (globalGalois _) ρ (shift τ i ρ)

def HasWeight (w : ℕ) : Prop :=
  ∃ v : Fin r → ℂ_[p], v ≠ 0 ∧ ∀ᶠ σ in localGalois p, ∀ s : ℂ_[p] ≃+* ℂ_[p], Isometry s →
    (∀ z, s (algebraMap (PadicAlgCl p) _ z) = algebraMap (PadicAlgCl p) _ (σ z)) →
    (ρ σ).map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ v) =
      algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]ˣ) : ℤ_[p]) ^ w • v

structure IsNodal : Prop where
  decomposes : ∃ π : Mat r (PadicAlgCl p), π * π = π ∧ π ≠ 0 ∧ π ≠ 1 ∧ ∀ᶠ σ in localGalois p, Commute π (ρ σ)
  no_line : ∀ v : Fin r → PadicAlgCl p, (∀ᶠ σ in localGalois p, ∃ c : PadicAlgCl p, ρ σ *ᵥ v = c • v) → v = 0
  no_hyperplane : ∀ v : Fin r → PadicAlgCl p, (∀ᶠ σ in localGalois p, ∃ c : PadicAlgCl p, v ᵥ* ρ σ = c • v) → v = 0
  weights : ∀ τ : Automorphism p, Isometry τ → ∀ w ≤ 1, HasWeight (shift τ 1 ρ) w

end germs

def memberMatrix {P : Type} [Group P] [TopologicalSpace P] {V : Subgroup P} {t : Character p V} {r : ℕ}
    (b : Module.Basis (Fin r) (PadicAlgCl p) (Member t)) (Ψ : Automorphism p → MulAut P)
    (σ : Automorphism p) : Mat r (PadicAlgCl p) :=
  LinearMap.toMatrix b b (memberAction t (restrictAut V (Ψ σ)))

section extensions
variable {K : Type} [Field K] [NumberField K]

structure IsWeil (p g : ℕ) [Fact p.Prime] (X : Extension K) : Prop where
  odd : p ≠ 2
  genus : 2 ≤ g
  surface : IsProSurfaceGroup p g X.Δ
  unmarked : X.cuspGroups = ∅
  layers : HasWeilLayers p X

def HasNode (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p) : Prop :=
  ∃ y : X.Δ, y ≠ 1 ∧ ∀ᶠ e : X.E in 𝓝 1, (∃ σ : Gal(PadicAlgCl p/ℚ_[p]), ∀ z, ι (X.proj e z) = σ (ι z)) →
    ∃ q : X.Δ, MulAut.conjNormal e y ∈ (Subgroup.zpowers (q * y * q⁻¹)).topologicalClosure

end extensions

variable (p)

def CurveOfNoNode : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p),
    IsWeil p g X → ¬HasNode X ι → ∃ Y : Curve p (PadicAlgCl p) X.Δ, (Marking.id X).Induces ι (localGalois p) Y.aut

def NodeSplitsMembers : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ → HasNode X ι →
    ∃ᶠ V : OpenNormalSubgroup X.Δ in atBot, ∃ᶠ t in generic p V.toSubgroup,
      ∀ (r : ℕ) (b : Module.Basis (Fin r) (PadicAlgCl p) (Member t)), IsNodal (memberMatrix b Ψ)

def MembersAreBig : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ →
    ∀ᶠ V : OpenNormalSubgroup X.Δ in atBot, ∃ (r : ℕ) (τ : Automorphism p), 2 ≤ r ∧ InInertia τ ∧
      ∀ e, ∀ᶠ t in generic p V.toSubgroup, ∃ b : Module.Basis (Fin r) (PadicAlgCl p) (Member t),
        IsBig (memberMatrix b Ψ) τ e

def BigMembersAreNotNodal : Prop :=
  ∀ r, 2 ≤ r → ∃ e, ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (Ψ : Automorphism p → MulAut X.Δ) (V : OpenNormalSubgroup X.Δ)
    (t : Character p V.toSubgroup) (b : Module.Basis (Fin r) (PadicAlgCl p) (Member t)) (τ : Automorphism p),
    IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ → IsOpen (t.ker : Set V.toSubgroup) →
    InInertia τ → IsBig (memberMatrix b Ψ) τ e → ¬IsNodal (memberMatrix b Ψ)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
