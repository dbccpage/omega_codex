import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Topology

namespace Prym
variable {G C : Type} [Group G] [Field C]

def conj : G →* Module.End C (G → C) where
  toFun e := LinearMap.funLeft C C fun x => e⁻¹ * x * e
  map_one' := by ext l x; simp
  map_mul' a b := by ext l x; simp [mul_assoc]

@[simp] theorem conj_apply (e : G) (l : G → C) (x : G) : conj e l x = l (e⁻¹ * x * e) := rfl

def power {p : ℕ} [Fact p.Prime] (O : Subgroup G) (μ : G → ℤ_[p]) (m : ℕ) (ζ : C) : G → C :=
  Set.indicator O fun x => ζ ^ (μ x).appr m

variable [TopologicalSpace G]

structure IsAdditiveOn {R : Type} [Add R] [TopologicalSpace R] (O : Set G) (l : G → R) : Prop where
  continuousOn : ContinuousOn l O
  map_mul : ∀ x ∈ O, ∀ y ∈ O, l (x * y) = l x + l y

structure IsCharacter (O : Subgroup G) (θ : G → C) : Prop where
  ne_zero_iff : ∀ x, θ x ≠ 0 ↔ x ∈ O
  map_mul : ∀ x ∈ O, ∀ y ∈ O, θ (x * y) = θ x * θ y
  eventually_eq_one : ∀ᶠ x in 𝓝 1, x ∈ O → θ x = 1

variable [TopologicalSpace C] [IsTopologicalRing C]

def part (θ : G → C) : Submodule C (G → C) where
  carrier := {l | (∀ x, θ x ≠ 1 → l x = 0) ∧ IsAdditiveOn {x | θ x = 1} l ∧
    ∀ d x, θ d ≠ 0 → l (d * x * d⁻¹) = θ d * l x}
  zero_mem' := ⟨by simp, ⟨continuousOn_const, by simp⟩, by simp⟩
  add_mem' hf hg := ⟨fun x h => by simp [hf.1 x h, hg.1 x h],
    ⟨hf.2.1.1.add hg.2.1.1, fun x hx y hy => by
      simp [hf.2.1.2 x hx y hy, hg.2.1.2 x hx y hy, add_add_add_comm]⟩,
    fun d x h => by simp [hf.2.2 d x h, hg.2.2 d x h, mul_add]⟩
  smul_mem' c _ hf := ⟨fun x h => by simp [hf.1 x h],
    ⟨hf.2.1.1.const_smul c, fun x hx y hy => by simp [hf.2.1.2 x hx y hy, mul_add]⟩,
    fun d x h => by simp [hf.2.2 d x h, mul_left_comm]⟩

def Fixes (θ : G → C) (e : G) : Prop := ∀ l ∈ part θ, conj e l = l

open Classical in
def trace (θ : G → C) (e : G) : C :=
  if h : ∀ l ∈ part θ, conj e l ∈ part θ then LinearMap.trace C (part θ) ((conj e).restrict h) else 0

end Prym

namespace Extension
open Prym
variable {K : Type} [Field K] (X : Extension K)

def IsCover (O : Subgroup X.E) : Prop := ∃ R : OpenSubgroup X.E, O = R.toSubgroup ⊓ X.Δ

variable [NumberField K]

def PartFinitelyRamified {p : ℕ} [Fact p.Prime] (θ : X.E → ℂ_[p]) : Prop :=
  ∃ U : OpenSubgroup X.E, ∀ᶠ v : Place K in cofinite, ∀ e ∈ U, IsInertia v (X.proj e) → Fixes θ e

def HasUnitClass (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (S : Subgroup X.E) (μ : X.E → ℤ_[ℓ]), X.IsCover S ∧ IsAdditiveOn S μ ∧ (∃ z ∈ S, IsUnit (μ z)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (O : Subgroup X.E) (θ : X.E → ℂ_[p]), X.IsCover O → O ≤ S →
      IsCharacter O θ → (∀ z ∈ S, IsUnit (μ z) → ∃ n : ℕ, z ^ n ∈ O ∧ θ (z ^ n) ≠ 1) →
      X.PartFinitelyRamified θ

def HasGoodPlaces : Prop :=
  ∀ (Y : X.Level) (V : Y.Layer 2), NaturalDensityOne {v : Place K | v ∈ X.curvePlaces ∧
    ∀ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal → UnramifiedAt V.ρ w}

end Extension

def Prym.FiniteRamification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.cuspGroups = ∅ →
    X.HasGoodPlaces → (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → X.HasUnitClass ℓ) →
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), X.FinitelyRamified ℓ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
