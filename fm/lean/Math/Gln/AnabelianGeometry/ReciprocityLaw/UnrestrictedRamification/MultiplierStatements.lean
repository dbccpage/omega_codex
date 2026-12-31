import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeightsDescent
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Weights

abbrev Extension.Level.withCusps {K : Type} [Field K] {X : Extension K} (Y : X.Level)
    (C : Set (Subgroup X.E)) : (X.withCusps C).Level :=
  { R := Y.R, L := Y.L, τ := Y.τ, proj := Y.proj, surjective := Y.surjective,
    proj_apply := Y.proj_apply }

def Extension.HasHyperbolicType {K : Type} [Field K] (X : Extension K) : Prop :=
  ∃ g n, 2 < 2 * g + n ∧ X.HasType g n

namespace Strong

section characters
variable {K L : Type} [Field K] [Field L] {p N : ℕ} [Fact p.Prime]

def determinant (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) : GaloisGroup L →ₜ* ℚ_[p] where
  toFun σ := (ρ σ).val.det
  map_one' := by simp
  map_mul' := by simp
  continuous_toFun := (Units.continuous_val.comp ρ.continuous).matrix_det

@[simp] theorem determinant_apply (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) (σ : GaloisGroup L) :
    determinant ρ σ = (ρ σ).val.det := rfl

def HasHodgeTateWeight (δ : GaloisGroup L →ₜ* ℚ_[p]) (ι : AlgebraicClosure L →+* ℂ_[p]) (a : ℕ) :
    Prop :=
  ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ᶠ g in Semilinear.nearOne ι,
    algebraMap ℚ_[p] ℂ_[p] (δ g.1.1) * g.1.2 z = Semilinear.cyclotomic p g.1.1 ^ a * z

def HasWeilWeight [NumberField L] (δ : GaloisGroup L →ₜ* ℚ_[p]) (m : ℕ) : Prop :=
  ∃ (w : Place L) (σ : GaloisGroup L), (p : 𝓞 L) ∉ w.asIdeal ∧ IsFrobenius w σ ∧
    ∀ ι : PadicAlgCl p →+* ℂ, ‖ι (algebraMap _ _ (δ σ))‖ ^ 2 = (w.asIdeal.absNorm : ℝ) ^ m

def IsOver [NumberField K] [Algebra K L] (ι : AlgebraicClosure L →+* ℂ_[p]) (v : Place K) : Prop :=
  ∀ x ∈ v.asIdeal, ‖ι (algebraMap K _ (x : K))‖ < 1

def IsBalancedAt [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (v : Place K) : Prop :=
  ∀ (Y : X.Level) (V : Y.Layer p) (ι : AlgebraicClosure Y.L →+* ℂ_[p]), IsOver ι v →
    ∃ a, 2 * a = V.N ∧ HasHodgeTateWeight (determinant V.ρ) ι a

end characters

def HeckeWeights : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime] (δ : GaloisGroup L →ₜ* ℚ_[p])
    (a : (AlgebraicClosure L →+* ℂ_[p]) → ℕ) (m : ℕ), p ≠ 2 → (∀ ι, HasHodgeTateWeight δ ι (a ι)) →
    HasWeilWeight δ m →
    (∀ m', HasWeilWeight δ m' → m' = m) ∧ ((∀ ι, 2 * a ι ≤ m) → ∀ ι, 2 * a ι = m)

structure Conversion : Prop where
  nonempty_layer : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.HasHyperbolicType →
    ∀ (Y : (X.withCusps ∅).Level) (p : ℕ) [Fact p.Prime], Nonempty (Y.Layer p)
  hodgeTateAt_iff : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.HasHyperbolicType →
    ∀ (p : ℕ) [Fact p.Prime], X.HodgeTateAt p ↔ ∀ ι, AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X ι)
  weightOne : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.HasHyperbolicType →
    ∀ (p : ℕ) [Fact p.Prime], X.HodgeTateAt p → X.HasWeightOneAt p →
      ∃ ι, AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X ι)
  layers : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : ℕ) [Fact p.Prime] (v : Place K),
      (∀ ι : _ →+* PadicAlgCl p, Induces ι v → AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X ι)) →
      ∀ (Y : X.Level) (V : Y.Layer p) (ι : AlgebraicClosure Y.L →+* ℂ_[p]), IsOver ι v →
        hodgeTatePart V.ρ ι 0 ⊔ hodgeTatePart V.ρ ι 1 = ⊤ ∧ (hodgeTatePart V.ρ ι 1 ≠ ⊥ →
          ∃ κ : _ →+* PadicAlgCl p, Induces κ v ∧ AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X κ))

def DeterminantWeight : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p N : ℕ) [Fact p.Prime]
    (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) (ι : AlgebraicClosure L →+* ℂ_[p]),
    hodgeTatePart ρ ι 0 ⊔ hodgeTatePart ρ ι 1 = ⊤ →
    ∃ a, (∀ b, HasHodgeTateWeight (determinant ρ) ι b ↔ b = a) ∧
      (hodgeTatePart ρ ι 1 = ⊥ → a = 0) ∧ (hodgeTatePart ρ ι 0 = ⊥ → a = N)

def HodgeTateOfCurve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K), p ≠ 2 →
      Induces ι v → v ∈ X.curvePlaces → AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X ι)

structure CurveDeterminants : Prop where
  weilWeight : ∀ (K k : Type) [Field K] [NumberField K] (v : Place K) [Field k] [Algebra K k]
    [Algebra (v.adicCompletion K) k] [IsScalarTower K (v.adicCompletion K) k]
    [FiniteDimensional (v.adicCompletion K) k] (X : Extension K), X.HasHyperbolicType → X.Model k →
    ∀ (p : ℕ) [Fact p.Prime] (Y : X.Level), p ≠ 2 → (p : 𝓞 K) ∉ v.asIdeal →
      (∀ V : Y.Layer p, HasWeilWeight (determinant V.ρ) V.N) ∧
      ∀ V : (Y.withCusps ∅).Layer p, ∃ m, m + Module.finrank ℚ_[p] (Y.H1 p) = 2 * V.N ∧
        HasWeilWeight (determinant V.ρ) m

def WeightsOfLocalCurve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ v ∈ X.curvePlaces, (p : 𝓞 K) ∈ v.asIdeal →
      X.WeightsAt v ∧ IsBalancedAt X p v

def BalancedOfWeightOne : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K), p ≠ 2 →
      Induces ι v → (∀ κ, AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ)) → AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X ι) →
      IsBalancedAt X p v

def WeilWeightOfWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ v : Place K, (2 : 𝓞 K) ∉ v.asIdeal → X.WeightsAt v → ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime],
      ∃ (Y : X.Level) (V : Y.Layer p), V.N ≠ 0 ∧ HasWeilWeight (determinant V.ρ) V.N

end Strong
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
