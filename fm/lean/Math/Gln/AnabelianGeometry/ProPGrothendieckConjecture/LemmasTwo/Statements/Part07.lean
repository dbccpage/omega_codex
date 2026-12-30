import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField Module Function Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
structure BoundedHomSpace₂ (p : ℕ) [Fact p.Prime] where
  E : Type
  [a : AddCommGroup E]
  [m : Module ℚ_[p] E]
  t : padicAbsGaloisGroup p → End ℚ_[p] E
  H : Set (padicAbsGaloisGroup p)
  rb : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (g : padicAbsGaloisGroup p → End ℚ_[p] M) (n : ℕ) (j : Fin n → M →ₗ[ℚ_[p]] E), (∀ σ ∈ H, Bijective (g σ) ∧ ∀ i, j i ∘ₗ g σ = t σ ∘ₗ j i) →
    LinearIndependent ℚ_[p] j → n ≤ 2 * finrank ℚ_[p] M
attribute [instance] BoundedHomSpace₂.a BoundedHomSpace₂.m
section
variable {p : ℕ} [Fact p.Prime] {E V V₁ : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V₁] [Module ℚ_[p] V₁]
def NoPairEquivariantMap (G : Set (End ℚ_[p] E × End ℚ_[p] V)) (d : End ℚ_[p] V) : Prop := ∀ n (W : Submodule ℚ_[p] (Fin n → V)) (j : (Fin n → V) →ₗ[ℚ_[p]] E), (∀ w ∈ W, d ∘ w ∈ W ∧ ∀ a ∈ G, a.2 ∘ w ∈ W ∧ j (a.2 ∘ w) = a.1 (j w)) → ∀ w ∈ W, j w = 0
variable {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u : F} (y : F) (π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p) (d δ : GaloisGroupOverLine k u) (m : ℕ)
def Tm : Prop := δ ∈ InertiaSetOfConstants π ∧ ∃ x w : F, (Qb p)⟮x⟯ = (Qb p)⟮u⟯ ∧ w ∈ (Qb p)⟮u, y⟯ ∧ (∃ c : Qb p, ‖c‖ < 1 ∧ (d ^ p ^ m) w = 1 + w + c • w) ∧
  (∀ U : ValuationSubring F, (∀ c : Qb p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (x - algebraMap _ F c) = 1)) → (∃ a : ℕ, (d ^ a) w ∈ U) ∧ (w ∈ U → U.valuation (w ^ p - w - x ^ 2) < 1)) ∧ δ x = x ∧ δ w = w
variable (g₁ : GaloisGroupOverLine k u →* End ℚ_[p] V₁)
def IsSecondModule : Prop := FiniteDimensional ℚ_[p] V₁ ∧ ∀ γ, π γ = 1 → γ y = y → g₁ γ = 1
def BoundedHomCondition (X : BoundedHomSpace₂ p) : Prop := NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ y = y ∧ π γ ∈ X.H) ∧ a = (X.t (π γ), g₁ γ)} (g₁ d)
variable {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ} (g : GaloisGroupOverLine k u → End ℚ_[p] V)
def InertiaActsByCorrespondences₂ (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω')) : Prop := (∃ X, Cv X ∅ ∧ ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ GermSpanOfClasses p X) ∧ (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∃ (J : Finset F) (J' : Finset Ω'), ∀ γ (s' : ConstantPreservingAutomorphisms (Qb p) Ω'),
    ⇑s'.1.2 = π γ → (∀ z ∈ J, γ z = z) → (∀ z ∈ J', s'.1.1 z = z) → ∀ v i, ψ (g γ v) i = ac p s' (ψ v i)) ∧
  ∀ X, Cv X ∅ → ∀ γ ∈ InertiaSetOfConstants π, ∃ A : Fin r → Fin r → RationalSpanOfAutomorphismsOver p (π γ), (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, (A i j).1 (ψ v j)) ∧ ∀ x ∈ GermSpanOfClasses p X, ∀ j, (fun i => (A i j).1 x) ∈ ⨆ ψ ∈ Ψ, ψ.range
end
def ForallGaloisModules (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (k : IntermediateField ℚ_[p] (Qb p)) (u _ : F) (_ : GaloisGroupOverLine k u →* padicAbsGaloisGroup p) (_ : GaloisGroupOverLine k u) (_ : ℕ) (V₁ : Type) [AddCommGroup V₁] [Module ℚ_[p] V₁],
    (GaloisGroupOverLine k u →* End ℚ_[p] V₁) → (Prop → Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (k : IntermediateField ℚ_[p] (Qb p)) (u : F) (π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p), ∃ 𝓕 : Filter (BoundedHomSpace₂ p), 𝓕.NeBot ∧ (∀ U ∈ nhds 1, ∀ᶠ X in 𝓕, X.H ⊆ U) ∧
    ∀ y d δ m (V₁ : Type) [AddCommGroup V₁] [Module ℚ_[p] V₁] g₁, IsCyclicCoveringOfLine y π d m → Tm y π d δ m → IsSecondModule y π g₁ → T p F k u y π d m V₁ g₁ fun c => ∀ᶠ X in 𝓕, BoundedHomCondition y π d δ g₁ X → c
def LineWithComplement : Prop := ForallGaloisModules fun p _ _ _ _ k u y π d m V₁ _ _ g₁ ev => ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]) (g : GaloisGroupOverLine k u →* End ℚ_[p] V), IsNewPartAction d m ι g → finrank ℚ_[p] V ≤ p ^ m * (p - 1) →
  ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (Ψ : Submodule ℚ_[p] (V × V₁ →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω')), InertiaActsByCorrespondences₂ π d (fun γ => (g γ).prodMap (g₁ γ)) Ψ → (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0) →
    ev (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0 ∧ CommutesWithFiniteFixingPairs ι Set.univ (ψ ∘ₗ .inl _ _ _))
def LC : Prop := ForallGaloisModules fun p _ F _ _ k u y π d m V₁ _ _ g₁ ev => ∀ (Y : Fin 1 → IntermediateField (Qb p) F) (θ : ℂ_[p]) (τ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p Y)) (H : Type) [AddCommGroup H] [Module ℂ_[p] H] (η : GaloisGroupOverLine k u →* End ℂ_[p] H) (l : CurveHomProduct p Y) (f : H)
  (P : V₁ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H), Y 0 = (Qb p)⟮u, y⟯ → IsPrimitiveRoot θ (p ^ (m + 1)) → l ≠ 0 → (τ d).eigenspace θ = ℂ_[p] ∙ l → η d = θ • 1 → Submodule.span ℂ_[p] (insert f (Set.range P)) = ⊤ →
  (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ (∀ μ : ℂ_[p], τ γ l = μ • l → η γ f = μ • f) ∧ ∀ v, P (g₁ γ v) = η γ (P v)) →
  ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') ε B, IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B → (∃ T ∈ B, T f ≠ 0) →
    ev (∃ T ∈ Submodule.span ℂ_[p] B, T f ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω'), ∀ g s ρ s' ρ' (μ : ℂ_[p]), IsCurvePermutingAction Y g 1 s ρ → IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ρ l = μ • l → ρ' (T f) = μ • T f)
def T3 : Prop := AbsoluteGenusZero.N.ForAllStableMapModules fun p _ _ E M _ _ _ _ _ C g L S d _ => ∀ δ, S = {d, δ} → (∃ j ∈ L, j ≠ 0 ∧ j ∘ₗ g δ = C.t δ ∘ₗ j) → ∀ (U : Type) [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U] (r : ℕ)
  (L' : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] Fin r → U)) (W : Submodule ℚ_[p] (Fin r → U)) (B : _ → Fin r → Fin r → End ℚ_[p] U), IndependenceExtendsToPadics L' → FiniteDimensional (RationalSubfieldOfPadics p) L' → (∀ j ∈ L', ∀ i, C.q i ∘ₗ j ∈ L') → Ψ ≠ ⊥ →
  (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ i, (∀ v, (∀ j ∈ L', j (ψ v i) = 0) → ψ v i = 0) ∧ ∀ j ∈ L', j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ C.EquivariantMaps₂ g) →
  (∀ γ ∈ insert 1 S, (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ B γ i k ∈ L') ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ k, B γ i k (ψ v k)) ∧ (∀ w ∈ W, (fun i => ∑ k, B γ i k (w k)) ∈ W) ∧ ∀ y k, (fun i => B γ i k y) ∈ (⨆ ψ ∈ Ψ, ψ.range) ⊔ W) →
  (∀ w ∈ W, ∀ i, ∑ k, B 1 i k (w k) = w i) → (∀ j : Fin r → Submodule.span ℚ_[p] (L' : Set (U →ₗ[ℚ_[p]] E)), (∀ w ∈ W, ∑ i, (j i).1 (∑ k, B δ i k (w k)) = C.t δ (∑ i, (j i).1 (w i))) → ∀ w ∈ W, ∑ i, (j i).1 (w i) = 0) →
  ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', ∀ i, j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ L
def TT : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℤ), a ≠ 0 → b ≠ 0 → a + b ≠ 0 → ∀ᶠ m in atTop, ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (k : IntermediateField ℚ_[p] (Qb p)) (u y : F) π (d γ : GaloisGroupOverLine k u) (w : Qb p),
  IsCyclicCoveringOfLine y π d m → y ^ p ^ (m + 1) = u ^ a * (u - 1) ^ b → w ^ p ^ (m + 1) = (a / (a + b)) ^ a * (a / (a + b) - 1) ^ b → γ ∈ InertiaSetOfConstants π → γ (w⁻¹ • y) = w⁻¹ • y → Tm y π d (γ ^ 2) m
def FewTwistsHaveMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : BoundedHomSpace₂ p) (V : Type) [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] (g : padicAbsGaloisGroup p → End ℚ_[p] V) (d s : End ℚ_[p] V) (t : End ℚ_[p] X.E) (m r : ℕ) (N : Finset ℕ),
  aeval d (cyclotomic (p ^ (m + 1)) ℤ) = 0 → Commute s d → Bijective s → (∀ σ ∈ X.H, Commute (g σ) d ∧ Bijective (g σ)) → finrank ℚ_[p] V ≤ r * (p ^ m * (p - 1)) →
  (∀ n ∈ N, n < p ^ (m + 1) ∧ ¬ NoPairEquivariantMap (insert (t, d ^ n * s) ((fun σ => (X.t σ, g σ)) '' X.H)) d) → N.card ≤ 2 * r
def TwoPieceStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E V : Type) (A : Fin 2 → Type) [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] [∀ i, AddCommGroup (A i)] [∀ i, Module ℚ_[p] (A i)] (φ : ∀ i, V →ₗ[ℚ_[p]] A i)
  (G : Set (End ℚ_[p] E × End ℚ_[p] V)) d (G' : ∀ i, Set (End ℚ_[p] E × End ℚ_[p] (A i))) (d' : ∀ i, End ℚ_[p] (A i)), (∀ v, (∀ i, φ i v = 0) → v = 0) →
  (∀ i, φ i ∘ₗ d = d' i ∘ₗ φ i ∧ (∀ a ∈ G, ∀ v, φ i v = 0 → φ i (a.2 v) = 0) ∧ (∀ b ∈ G' i, ∃ a ∈ G, a.1 = b.1 ∧ φ i ∘ₗ a.2 = b.2 ∘ₗ φ i) ∧ NoPairEquivariantMap (G' i) (d' i)) → NoPairEquivariantMap G d
def OfS : Prop := LineWithComplement → LC
end ProPGrothendieck.MotivicMarkedExtensions.S
