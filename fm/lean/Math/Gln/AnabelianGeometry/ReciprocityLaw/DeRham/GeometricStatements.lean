import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Matrix

section
variable {p : ℕ} [Fact p.Prime]

def IsCurveRep (N : ℕ) (τ : LocalRep p N) : Prop :=
  ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (C : FieldCurve k) (θ : PadicAlgCl p →ₐ[k] C.Ω)
    (b : Module.Basis (Fin N) ℚ_[p] (Reduction.cohomology C p)), FiniteDimensional ℚ_[p] k ∧
    ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) (g : LocalGroup p), (∀ y, θ (g y) = s (θ y)) → Reduction.ActsBy b s (τ g)

variable {L : Type} [Field L] {N : ℕ} (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p])

def IsCurveHomology : Prop :=
  ∃ (C : FieldCurve L) (θ : AlgebraicClosure L →+* C.Ω),
    (∀ x : L, θ (algebraMap L _ x) = algebraMap L _ x) ∧ Reduction.IsHomology C θ ρ

def IsSelfDual : Prop :=
  ∃ J : Matrix (Fin N) (Fin N) ℚ_[p], J.det ≠ 0 ∧ ∀ σ, ∃ μ : ℚ_[p], (ρ σ).valᵀ * J * (ρ σ).val = μ • J

end

def Approximation : Prop :=
  ∀ (p N : ℕ) [Fact p.Prime] (τ : LocalRep p N), p ≠ 2 → IsCurveRep N τ → ∃ G, IsRep G τ ∧
    ∀ ε : ℝ, 0 < ε → ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) (e : AlgebraicClosure L →+* PadicAlgCl p),
      IsCurveHomology ρ ∧ ∀ g ∈ G, ∃ σ : GaloisGroup L, (∀ x, e (σ x) = g (e x)) ∧
        ∀ i j, ‖(ρ σ).val i j - τ g i j‖ < ε

def FiltrationOfWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (V : X.topLevel.Layer p) (e : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K), p ≠ 2 →
    X.IsClosedSurface → (∀ x ∈ v.asIdeal, ‖e (algebraMap K _ (x : K))‖ < 1) → X.WeightsAt v →
    HasFiltration IsCurveRep (localRep (L := K) V.ρ e)

def PoincareDuality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (V : X.topLevel.Layer p), p ≠ 2 → X.IsClosedSurface → V.N ≠ 0 ∧ IsSelfDual V.ρ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
