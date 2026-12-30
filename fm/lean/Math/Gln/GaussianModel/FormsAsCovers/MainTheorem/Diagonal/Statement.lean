import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.GradedPiece
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.LargerConstants.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Set Seeds PartialClassEmbedding
open scoped ENNReal NNReal

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d)

local notation "𝔽" => X.self.Fn
local notation "𝔤" => ParametrisedFamilies.gauge _

structure MatrixSequenceModule where
  (R N : Type)
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [length : BigLength R]
  [group : AddCommGroup N]
  [module : Module R N]
  y : UltraPower X.F tripleUltrafilter →+* Module.End R N

attribute [instance] MatrixSequenceModule.ring MatrixSequenceModule.algebra MatrixSequenceModule.length MatrixSequenceModule.group MatrixSequenceModule.module

variable {X}

namespace MatrixSequenceModule
variable (A : MatrixSequenceModule X) {h : (convex P).Convex} (T : Test (X.self.all.axes h)) (H : P → ℝ) (β : Set (X.self.Fn →ₒ X.self.Fn)) (b K K' : ℕ) (δ : ℝ) (m η : ℝ≥0)

abbrev Sub := Submodule A.R A.N

def Full (Z : A.Sub) : Prop := ∀ c : UltraPower X.k tripleUltrafilter, Z ≤ Z.comap (A.y (emb _ _ c))

def TranslatesApproximateTest (Γ : A.Sub) (ℓ : ℕ → ℝ≥0) (a : (𝔽 →ₒ 𝔽) → ℝ) : Prop := ∀ g ∈ β, ∃ Z, Fits T K δ m η (A.y.comp (raise.comp g).toRingHom) Z ℓ (a g) ∧ (∀ D, A.Full (Z D)) ∧
  ∀ s ∈ secs X (δ • H), Z 0 ≤ Γ.comap (A.y (raise s))

variable (h) in
structure Cover where
  V : Type
  [group : AddCommGroup V]
  [module : Module A.R V]
  u : X.self.Fn →+* Module.End A.R V
  of : A.Sub → Deg h → Submodule A.R V
  mono : Monotone of
  lattice (Z) : IsLattice u (of Z)
  odd : Set (A.N →ₗ[A.R] V)
  turn (g : 𝔖) (v : V) : (∀ p q : V →ₗ[A.R] A.N, (∀ f ∈ odd, ∀ s, ∃ a, p ∘ₗ u s ∘ₗ f = A.y a ∧
    q ∘ₗ u (g • s) ∘ₗ f = A.y (TestsBoundedBy.spare (TestsBoundedBy.spare (TestsBoundedBy.spare g)) • a)) → q v = 0) → v = 0
  const : ∀ f ∈ odd, ∀ c ξ, u (emb X.self.C _ c) (f ξ) = f (A.y (raise (emb X.self.C X.self.Fn (ev (ev (ev c))))) ξ)
  dense {Z} (D) : A.Full Z → 𝔤 (of Z D) ⊥ ≤ 𝔤 (⨆ (f) (_ : f ∈ odd ∧ Z.map f ≤ of Z D), Z.map f) ⊥
  injects [NeZero d] {ι J : Type} [Fintype ι] [Fintype J] {Y j s} {c : ι → _} {ρ : _ →+* Module.End A.R A.N} (f : J → odd) (ξ : J → A.N) :
    Far.Halves.Loom.IsCombination (X := X) Y j s c → ρ.comp j.toRingHom = A.y →
      ∑ l, ∑ i, u (s i) ((f l).1 (ρ (emb Y.flat.C Y.flat.Fn (ev (ev (ev (c i))))) (ξ l))) = 0 → ∑ l, (f l).1 (ξ l) = 0

attribute [instance] Cover.group Cover.module

variable (h) in
structure SubspaceToLatticeMap where
  V : Type
  [group : AddCommGroup V]
  [module : Module A.R V]
  u : X.self.Fn → Module.End A.R V
  action : IsAction (secs X) u
  μ : ℝ≥0
  pos : 0 < μ
  n : ℕ
  label : ℕ → X.self.Fn →ₒ X.self.Fn
  weight : ℕ → ℝ≥0
  sum : ∑ i ∈ .range n, weight i = μ
  of : A.Sub → Deg h → Submodule A.R V
  sup (Z Z') : of (Z ⊔ Z') = of Z ⊔ of Z'
  bot : of ⊥ = ⊥
  lattice (Z) : IsLattice u (of Z)
  lift (π : Module.End A.R A.N) : (∀ s, Commute π (A.y s)) → ∃ f : Module.End A.R V, (∀ ⦃D s⦄, s ∈ secs X D → Commute f (u s)) ∧ ∀ Z D, (of Z D).map f = of (Z.map π) D
  injective {D s} (Z a) : s ∈ secs X D → IsUnit s → of Z a ⊓ (u s).ker = ⊥
  first {Z} : A.Full Z → μ * 𝔤 Z ⊥ ≤ 𝔤 (of Z 0) ⊥
  free : A.Cover h
  p : free.V →ₗ[A.R] V
  comm {D s} : s ∈ secs X D → p ∘ₗ free.u s = u s ∘ₗ p
  image (Z D) : (free.of Z D).map p = of Z D

attribute [instance] SubspaceToLatticeMap.group SubspaceToLatticeMap.module

variable {A} in
abbrev SubspaceToLatticeMap.θ (_ : A.SubspaceToLatticeMap h) : Twist X := 1

variable {A} in
theorem SubspaceToLatticeMap.mono (L : A.SubspaceToLatticeMap h) : Monotone L.of := .of_map_sup L.sup

variable {A} in
def SubspaceToLatticeMap.Keeps (B : A.SubspaceToLatticeMap h) (Γ : A.Sub) (ℓ : ℕ → ℝ≥0) (a : (𝔽 →ₒ 𝔽) → ℝ) : Prop := letI g := (convex P).polar h
  ∀ ⦃M⦄ ⦃f : ℝ≥0⦄, IsLattice B.u M → M ≤ B.of ⊤ → 0 < f → B.μ * η ≤ f → 𝔤 (B.of Γ 0) (M 0) ≤ f → (∀ n ≤ K, 𝔤 (M (n • g + δ • g)) ⊥ ≤ B.μ * ℓ n + f) →
    (∀ n ≤ K, B.μ * ℓ n ≤ 𝔤 (M (n • g + δ • g)) ⊥ + ↑(K' * f)) ∧ T.Has (B.action.exact h B.θ).hom b (fun D => M (D + δ • g)) (K' * f)
      (∑ i ∈ .range B.n, B.weight i * a (B.label i))

end MatrixSequenceModule

variable (B : Base X) (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) (H : P → ℝ)

def MatrixSequenceModule.Cover.IsFinite {A : MatrixSequenceModule X} {h} (F : A.Cover h) : Prop := ∀ ⦃Z⦄, A.Full Z → (∀ n, 𝔤 (⨆ s ∈ wide n, Z.map (A.y s)) ⊥ ≠ ∞) → ∀ D, 𝔤 (F.of Z D) ⊥ ≠ ∞

structure Deep {I : Type} (l : Filter I) where
  E : I → B.cone
  h : I → (convex P).Convex
  eq (i) : (h i).1 = H + E i
  deep : Tendsto E l B.deep
  A : I → MatrixSequenceModule X

variable {B H} in
structure Deep.Rows {I : Type} {l : Filter I} (S : Deep B H l) (τ m : ℝ) (ω : ℝ → ℝ) (Z : ℝ × ℝ → ∀ i, (S.A i).Sub) : Prop where
  full {a} (i) : a ∈ Icc 0 (τ, τ) → (S.A i).Full (Z a i)
  bounded {a} : a ∈ Icc 0 (τ, τ) → ∀ᶠ i in l, 𝔤 (Z a i) ⊥ ≤ .ofReal m
  gap {a b} {θ : ℝ} : 0 ≤ a → a ≤ b → b ≤ (τ, τ) → b ≤ a + (θ, θ) → 0 < θ → ∀ᶠ i in l, 𝔤 (Z b i) (Z a i) ≤ .ofReal (ω θ)
  base {a b e} (i) : a ∈ Icc 0 τ → 0 ≤ b → 0 ≤ e → b + e ≤ τ → ∀ s ∈ B.secs (e • (S.E i).1), Z (a, b) i ≤ (Z (a, b + e) i).comap ((S.A i).y (raise s))
  spread {a b e} (n) : a ∈ Icc 0 τ → 0 ≤ b → 0 < e → b + e ≤ τ → ∀ᶠ i in l, ∀ s ∈ wide n, Z (a, b) i ≤ (Z (a, b + e) i).comap ((S.A i).y s)
  takes {a b e} : b ∈ Icc 0 τ → 0 ≤ a → a ≤ e → e < τ → ∀ ε > 0, ∃ η > 0, ∀ s, IsSlow X η ((e - a) • H) s →
    ∀ᶠ i in l, 𝔤 ((Z (a, b) i).map ((S.A i).y (raise s))) (Z (e, b) i) ≤ ε

variable {B H} in
def Deep.Feeds {I : Type} {l : Filter I} (S : Deep B H l) (Z : ℝ × ℝ → ∀ i, (S.A i).Sub) (j : ℝ) (U : ∀ i, (S.A i).Sub) (G : I → B.cone) : Prop :=
  ∀ e ∈ Ioo (0 : ℝ) 2⁻¹, ∀ᶠ i in l, ∀ s ∈ B.secs (G i + e • (S.E i).1), U i ≤ (Z (0, j + 2 * e) i).comap ((S.A i).y (raise s))

variable (β : Set (X.self.Fn →ₒ X.self.Fn))

def HasSmoothings (b K K' : ℕ) : Prop := ∀ ⦃H⦄, IsConvex H → IsLarge H → ∀ ⦃I⦄ ⦃l : Filter I⦄ (S : Deep B H l) (T : ∀ i, Test (X.self.all.axes (S.h i))), (∀ i, (T i).IsPlain) →
  ∀ ⦃τ m ω⦄ ⦃𝓩 : Finset _⦄ ⦃J : Finset ℝ⦄, 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → (∀ Z ∈ 𝓩, S.Rows wide τ m ω Z) → (∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ) → 0 < τ → ∀ δ > 0, ∀ ε > (0 : ℝ≥0), ∀ m',
    ∀ 𝓤 : Finset ((∀ i, (S.A i).Sub) × (I → B.cone)), (∀ u ∈ 𝓤, ∀ᶠ i in l, (S.A i).Full (u.1 i) ∧ u.1 i ≤ ⨆ Z ∈ 𝓩, Z 0 i) →
    ∃ μ > 0, ∃ ν, ∀ᶠ i in l, ∃ L : (S.A i).SubspaceToLatticeMap (S.h i), L.μ ∈ Icc μ ν ∧ (∀ k, L.label k ∈ β) ∧
      (L.free.IsFinite wide ∧ ∀ Z ∈ 𝓩, ∀ j ∈ J, 𝔤 (L.free.of (Z 0 i) (j • (convex P).polar (S.h i))) ⊥ ≤ ν) ∧
      ∀ Z ∈ 𝓩, (∀ j ∈ J, 𝔤 (L.of (Z 0 i) (j • (convex P).polar (S.h i)) ⊔
        ⨆ (u ∈ 𝓤) (_ : S.Feeds Z j u.1 u.2) (D : Deg (S.h i)) (_ : D.1 ≤ j • H + u.2 i), L.of (u.1 i) D) ⊥ ≤ L.μ * (𝔤 (Z (j, j) i) ⊥ + ε)) ∧
      ∀ Γ ≤ Z 0 i, (S.A i).Full Γ → ∀ ⦃η ℓ a⦄, (S.A i).TranslatesApproximateTest (T i) H β K' δ m' η Γ ℓ a → L.Keeps (T i) b K K' δ η Γ ℓ a

end FormsAsCovers.Summit.Diagonal
