import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
section
variable (Λ : Type) [CommRing Λ] (G : Type) [Group G] (S : Type) [MulAction G S]
def funRep : Rep Λ G := Rep.of (X := S → Λ)
  { toFun g := LinearMap.funLeft Λ Λ fun s : S => g⁻¹ • s
    map_one' := by ext; simp
    map_mul' a b := by ext; simp [LinearMap.funLeft, mul_smul] }
variable {G S} {S' : Type} [MulAction G S']
def funPull (π : S' →[G] S) : funRep Λ G S ⟶ funRep Λ G S' :=
  Rep.ofHom ⟨LinearMap.funLeft Λ Λ π, fun g => by
    ext f s; exact congrArg f (map_smul π g⁻¹ s).symm⟩
end
structure Unif {X : SmallScheme₂} (f : X ⟶ Sp ℂ) (G D S : Type) [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S]
    (u : D → S → Pts f) : Prop where
  loc : ∀ s, IsLocalHomeomorph fun x => u x s
  srj : ∀ y, ∃ x s, u x s = y
  fib : ∀ x s x' s', u x s = u x' s' ↔ ∃ g : G, g • x = x' ∧ g • s = s'
  fre : ∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1
def Orient (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D] : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : MulAction H D)
    (_ : ContinuousSMul H D) (ρ : G →* H), ∀ g, (∀ x : D, ρ g • x = g • x) ∧ Joined 1 (ρ g)
def Main : Prop := ∀ (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (d : ℕ) (X Xb : SmallScheme₂) (j : X ⟶ Xb) [IsOpenImmersion j]
  (f : Xb ⟶ Sp ℂ) [SmoothOfRelativeDimension d (j ≫ f)] (G D S : Type) [Group G] [TopologicalSpace D] [MulAction G D]
  [MulAction G S] (u : D → S → Pts (j ≫ f)), IsProj f → Nonempty (D ≃ₜ (Fin (2 * d) → ℝ)) → Orient G D →
  Unif (j ≫ f) G D S u → ∃ β : ∀ b : ℕ, EtaleHypercohomology (done Λ X) b ≃ₗ[Λ] groupCohomology (funRep Λ G S) b,
    ∀ (C : SmallScheme₂) (c₁ c₂ : C ⟶ X) [IsFinite c₁] [Etale c₁] [IsFinite c₂] [Etale c₂] (h : c₂ ≫ j ≫ f = c₁ ≫ j ≫ f)
      (S' : Type) [MulAction G S'] (u' : D → S' → Pts (c₁ ≫ j ≫ f)) (π₁ π₂ : S' →[G] S),
      Unif (c₁ ≫ j ≫ f) G D S' u' → (∀ x s, (u' x s).map c₁ rfl = u x (π₁ s)) →
      (∀ x s, (u' x s).map c₂ h = u x (π₂ s)) →
      (∀ s, (π₁ ⁻¹' {s}).Finite) → (∀ s, (π₂ ⁻¹' {s}).Finite) →
      ∀ (Cb : SmallScheme₂) (jC : C ⟶ Cb) [IsOpenImmersion jC] (cb₁ cb₂ : Cb ⟶ Xb), IsProj (cb₁ ≫ f) → cb₂ ≫ f = cb₁ ≫ f →
      IsPullback jC c₁ cb₁ j → IsPullback jC c₂ cb₂ j →
      ∀ (P : EtaleCohomologyTheory.D Λ X) (φ : DerivedArrowOver c₂ 0 (done Λ C) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P), IsTr φ τ →
      ∀ σ : funRep Λ G S' ⟶ funRep Λ G S, (∀ (a : S' → Λ) (s : S), (σ.hom a : S → Λ) s = ∑ᶠ s' ∈ π₂ ⁻¹' {s}, a s') →
      ∀ (b : ℕ) (x : EtaleHypercohomology (done Λ X) b), β b (trL hφ τ b (puL Λ c₁ b x)) =
        groupCohomology.map (MonoidHom.id G) (funPull Λ π₁ ≫ σ) b (β b x)
def InvDom : Prop := ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin n → ℝ), IsOpen U → ContinuousOn g U →
  Set.InjOn g U → IsOpen (g '' U)
def ConvexCell : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V),
  IsOpen U → Convex ℝ U → U.Nonempty → Nonempty (U ≃ₜ (Fin (Module.finrank ℝ V) → ℝ))
end UniformisedCohomology
