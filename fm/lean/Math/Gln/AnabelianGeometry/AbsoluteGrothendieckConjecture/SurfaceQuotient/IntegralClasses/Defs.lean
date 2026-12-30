import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ]

def cosetConvolution (V : Subgroup Φ) (f g : Φ → ℤ_[p]) (q : Φ) : ℤ_[p] :=
  ∑ᶠ t : Φ ⧸ V, f (t.out) * g ((t.out)⁻¹ * q)

open Classical in
def cosetIndicator₂ (V : Subgroup Φ) (y q : Φ) : ℤ_[p] := if (q : Φ ⧸ V) = (y : Φ ⧸ V) then 1 else 0

def isCompatibleEquivariantFamily (R : Subgroup Φ) (V : ℕ → Subgroup Φ) (la : ℕ → Φ → Φ → ℤ_[p]) : Prop :=
  (∀ (i : ℕ) (r q : Φ), ∀ v ∈ V i, la i r (q * v) = la i r q) ∧
  (∀ i : ℕ, ∀ r ∈ R, ∀ q : Φ,
    la i r q = ∑ᶠ t : V i ⧸ (V (i + 1)).subgroupOf (V i), la (i + 1) r (q * (t.out : Φ))) ∧
  (∀ (i : ℕ) (q : Φ), ContinuousOn (fun r : Φ => la i r q) R) ∧
  (∀ i : ℕ, ∀ r ∈ R, ∀ r' ∈ R, ∀ q : Φ, la i (r * r') q = la i r q + la i r' q) ∧
  (∀ (i : ℕ) (y : Φ), ∀ r ∈ R, ∀ q : Φ, la i (y * r * y⁻¹) q = la i r (y⁻¹ * q))

def isCrossedHomFamily (R : Subgroup Φ) (V : ℕ → Subgroup Φ) (la : ℕ → Φ → Φ → ℤ_[p]) (ι : Type)
    [Fintype ι] (ρ : ℕ → ι → Φ → ℤ_[p]) : Prop :=
  (∀ (i : ℕ) (j : ι) (q : Φ), ∀ v ∈ V i, ρ i j (q * v) = ρ i j q) ∧
  (∀ i : ℕ, ∃ C : ι → Φ → Φ → ℤ_[p], (∀ (j : ι) (q : Φ), Continuous fun y : Φ => C j y q) ∧
    (∀ (j : ι) (y z q : Φ), C j (y * z) q = C j y q + C j z (y⁻¹ * q)) ∧
    (∀ (j : ι) (y q : Φ), ∀ v ∈ V i, C j y (q * v) = C j y q) ∧
    ∀ (j : ι), ∀ r ∈ R, ∀ q : Φ, C j r q = cosetConvolution p (V i) (la i r) (ρ i j) q) ∧
  ∀ (i : ℕ) (y : Φ), ∃ a : ι → Φ → ℤ_[p], (∀ (j : ι) (q : Φ), ∀ v ∈ V i, a j (q * v) = a j q) ∧
    ∀ q : Φ, cosetIndicator₂ p (V i) y q - cosetIndicator₂ p (V i) 1 q = ∑ j : ι, cosetConvolution p (V i) (ρ i j) (a j) q

def hasDegreeRelationAtRelator (x₀ : Φ) (R : Subgroup Φ) (V : ℕ → Subgroup Φ) (la : ℕ → Φ → Φ → ℤ_[p]) (c : ℕ) : Prop :=
  ∀ (i : ℕ) (β : Φ → ℤ_[p]), Inv R (V i) β → ((p : ℤ_[p]) ^ c - la 0 x₀ 1) * cor ⊤ (V i) β x₀ = 0

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
