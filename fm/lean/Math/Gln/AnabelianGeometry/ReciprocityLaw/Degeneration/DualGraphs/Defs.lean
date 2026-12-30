import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.SubgroupCusps
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open NumberField Filter Matrix

section
variable {K : Type} [Field K] [NumberField K] (X : Extension K) (u : Place K)

structure IsTame (U : Subgroup X.E) (ℓ : ℕ) : Prop where
  isOpenIn : IsOpenIn U X.Δ
  normal : U.Normal
  index : (U.relIndex X.Δ : 𝓞 K) ∉ u.asIdeal
  prime : (ℓ : 𝓞 K) ∉ u.asIdeal

structure DualGraph where
  vertices : ℕ
  edges : ℕ
  D : Fin vertices → Subgroup X.E
  c : Fin edges → X.E
  le : ∀ v, D v ≤ X.Δ
  mem : ∀ i, c i ∈ X.Δ
  cuspidal : X.cuspidal ⊆ conjugates X.Δ D
  trace : ∀ U (ℓ : ℕ) [Fact ℓ.Prime], IsTame X u U ℓ → ∀ g ∈ X.Δ,
    ∀ T : Module.End ℚ_[ℓ] (homs ℚ_[ℓ] U (conjugates X.Δ D)),
      (∀ f x, (T f).1 x = f.1 (g * x * g⁻¹)) → LinearMap.trace _ _ T =
        1 - ∑ v, (fixedCosets U X.Δ (D v) g : ℚ_[ℓ]) +
          ∑ i, (fixedCosets U X.Δ (Subgroup.zpowers (c i)) g : ℚ_[ℓ])
  inertia : ∀ e₀, IsInertia u (X.proj e₀) → ∃ e, IsConj e₀ e ∧ ∀ U (ℓ : ℕ) [Fact ℓ.Prime],
    IsTame X u U ℓ → ∃ n > 0, ∀ f ∈ homs ℚ_[ℓ] U ∅,
      f ∘ MulAut.conj (e ^ n) - f ∈ homs ℚ_[ℓ] U (conjugates X.Δ D)
  frobenius : ∀ e₀, IsFrobenius u (X.proj e₀) → ∃ e, IsConj e₀ e ∧ ∀ U (ℓ : ℕ) [Fact ℓ.Prime],
    IsTame X u U ℓ → (∃ n > 0, ∀ f ∈ homs ℚ_[ℓ] U (conjugates X.Δ D), f ∘ MulAut.conj (e ^ n) = f) ∧
      ∀ n > 0, ∀ f ∈ homs ℚ_[ℓ] U ∅, f ∘ MulAut.conj (e ^ n) - f ∈ homs ℚ_[ℓ] U (conjugates X.Δ D) →
        f ∈ homs ℚ_[ℓ] U (conjugates X.Δ D)
  primitive : X.cuspGroups = ∅ → ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ u.asIdeal → ∀ i,
    ∃ n : ℕ, ∃ f ∈ homs ℤ_[ℓ] (squares X.Δ) ∅, f (c i ^ n) = 1
  cycles : X.cuspGroups = ∅ → edges ≠ 0 → ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ u.asIdeal →
    2 ≤ Module.finrank ℚ_[ℓ] (homs ℚ_[ℓ] (squares X.Δ) (conjugates X.Δ D))
  smooth : X.cuspGroups = ∅ → edges = 0 → u ∈ X.curvePlaces ∧ ∃ v, D v = X.Δ

def HasDualGraphs : Prop :=
  ∃ N : ℕ, ∀ᶠ u in cofinite, X.WeightsAt u → ∃ Γ : DualGraph X u, Γ.vertices ≤ N ∧ Γ.edges ≤ N

def HasGraphCharacters : Prop :=
  ∃ N : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (V : Y.Layer ℓ) ρ, Y.geom.Normal → V.ExtendsTo ρ →
    ∀ᶠ u in cofinite, X.WeightsAt u → ∀ e, IsFrobenius u (X.proj e) →
      ∃ (a b : ℕ) (D : Fin a → Subgroup X.E) (c : Fin b → X.E), a ≤ N ∧ b ≤ N ∧ (∀ v, D v ≤ X.Δ) ∧
        (∀ i, c i ∈ X.Δ) ∧ ∀ g ∈ X.Δ, ∀ T : Module.End ℚ_[ℓ] (rootPart (ρ e).val),
          (∀ x, (T x).1 = (ρ g).val *ᵥ x.1) → LinearMap.trace _ _ T =
            1 - ∑ v, (fixedCosets Y.geom X.Δ (D v) g : ℚ_[ℓ]) +
              ∑ i, (fixedCosets Y.geom X.Δ (Subgroup.zpowers (c i)) g : ℚ_[ℓ])

end

def ClosedDualGraphs : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsClosedSurface → HasDualGraphs X

def ToricRankDrops : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (Y₀ : X.Level),
    X.IsHyperbolic → Y₀.geom.Normal → ∃ (Y Y₁ : X.Level) (k : ℕ), Y.geom.Normal ∧ Y₁.geom.Normal ∧
      Y.geom ≤ Y₀.geom ∧ Y₁.geom ≤ Y.geom ∧ Y₁.geom.relIndex Y.geom = p ^ k ∧
      (∀ x ∈ Y.geom, x ∈ X.cuspidal → x ∈ Y₁.geom) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V₀ : Y₀.Layer ℓ) (V : Y.Layer ℓ) (V₁ : Y₁.Layer ℓ) ρ₀ ρ ρ₁,
        V₀.ExtendsTo ρ₀ → V.ExtendsTo ρ → V₁.ExtendsTo ρ₁ → ∀ᶠ u in cofinite, X.WeightsAt u →
          ∀ e, IsFrobenius u (X.proj e) → rootPart (ρ₀ e).val ≠ ⊥ →
            (Module.finrank ℚ_[ℓ] (rootPart (ρ₁ e).val) - 1 : ℤ) <
              p ^ k * (Module.finrank ℚ_[ℓ] (rootPart (ρ e).val) - 1)

def GoodReductionCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsClosedSurface →
    ∃ (Y : X.Level) (T : Set (Place K)), Y.geom.Normal ∧ T ⊆ X.curvePlaces ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y' : X.Level) (V : Y'.Layer ℓ), ∀ᶠ u in cofinite, u ∈ T →
        ∀ w : Place Y'.L, w.asIdeal.LiesOver u.asIdeal → UnramifiedAt V.ρ w) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ) ρ, V.ExtendsTo ρ → ∀ᶠ u in cofinite, X.WeightsAt u →
        ∀ e, IsFrobenius u (X.proj e) → rootPart (ρ e).val = ⊥ → u ∈ T

def PrimitivePowers : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (g ℓ : ℕ) [Fact ℓ.Prime] (a b : Fin g → G), 2 ≤ g → ℓ ≠ 2 →
    IsSurfacePresentation a b (Fin.elim0 : Fin 0 → G) →
    ∃ S : OpenSubgroup G, ∃ η ∈ homs (ZMod ℓ) S.toSubgroup ∅,
      ∀ x, ∀ f ∈ homs (ZMod ℓ) (⊤ : Subgroup G) ∅, f x ≠ 0 → ∃ n : ℕ, η (x ^ n) ≠ 0

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
