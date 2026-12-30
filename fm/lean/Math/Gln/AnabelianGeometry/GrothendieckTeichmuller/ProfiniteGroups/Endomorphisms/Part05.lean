import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
namespace ProfiniteEndomorphisms
def GaugeChainBound : Prop := Base → ∀ (B : Fam) (L : Type) [Field L] (ι : L →+* ℂ) (A : Type 1) [Nonempty A]
  (K : A → Subfield L) (σ : ∀ a, K a →+* ℂ) (E : A → Fam),
  (∀ a, Good (ι.comp (K a).subtype) (σ a) (E a) B) →
  (∀ a b, ∃ c, ∀ d ∈ ({a, b} : Set A), ∃ h : K d ≤ K c, (σ c).comp (Subfield.inclusion h) = σ d ∧
    Agree (ι.comp (K d).subtype) (E d) (E c)) →
  ∃ (σ' : (⨆ a, K a : Subfield L) →+* ℂ) (E' : Fam), Good (ι.comp (⨆ a, K a).subtype) σ' E' B ∧
    ∀ a, σ'.comp (Subfield.inclusion (le_iSup K a)) = σ a ∧ Agree (ι.comp (K a).subtype) (E a) E'
def RestrictionAlongFieldMap : Prop := ∀ (B E : Fam) (K L : Type) [Field K] [Field L] (e : K →+* L) (ι σ : L →+* ℂ),
  Good ι σ E B → Good (ι.comp e) (σ.comp e) E B
def ZornGaugeExtension : Prop := Base → GaugeChainBound → RestrictionAlongFieldMap → ZornStep

def B1 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosure k L]
  (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ), (∀ n : ℕ, n ≠ 0 → v n = 1) →
  ∀ (Z : Finset L) (z : k), (∀ c ∈ Z, ∀ c', IsConjRoot k c c' → c' ∈ Z) → (∀ c ∈ Z, v c < v (algebraMap k L z)) →
  ∃ (F : k[X]) (Z' : Finset k), F.Monic ∧ 0 < F.natDegree ∧ F.eval z ∉ Z' ∧
    ∀ c : L, c ∈ Z ∨ aeval c (derivative F) = 0 → ∃ ζ ∈ Z', aeval c F = algebraMap k L ζ
structure Cert {K T : Type} [Field K] [Fintype T] (g A D : K[X][X]) (Z : T → K[X]) (z Δ : K[X]) : Prop where
  ne : Δ ≠ 0
  inj : Function.Injective fun o : Option T => o.elim z Z
  cop : ∃ U V, U * A + V * D = C Δ
  lead : D.leadingCoeff ∣ Δ
  pos : 0 < D.natDegree
  inf : ∃ t, (A - C (Z t) * D).degree < D.degree
  dvd : g ∣ A - C z * D
  crit : ∃ (N : ℕ) (H : K[X][X]),
    C Δ * (D * ∏ t, (A - C (Z t) * D)) ^ N = (derivative A * D - A * derivative D) * H
  sep : ∃ U V, U * g + V * derivative g = C Δ
def B2 : Prop := B1 → ∀ (K : Type) [Field K] [CharZero K] (g : K[X][X]), g.Monic →
  (g.map (algebraMap K[X] (RatFunc K))).Separable → 0 < g.natDegree →
  ∃ (T : Type) (_ : Fintype T) (_ : Nontrivial T) (A D : K[X][X]) (Z : T → K[X]) (z Δ : K[X]), Cert g A D Z z Δ
def B3 : Prop := ∀ (K T : Type) [Field K] [Fintype T] (g A D : K[X][X]) (Z : T → K[X]) (z Δ : K[X]),
  Cert g A D Z z Δ → ∀ (e : K[X] →+* ℂ), e Δ ≠ 0 → (g.map e).Separable ∧ IsCoprime (A.map e) (D.map e) ∧
    ∀ w : ℂ, (∀ t, w ≠ e (Z t)) →
      (A.map e - C w * D.map e).natDegree = D.natDegree ∧ (A.map e - C w * D.map e).Separable
abbrev RationalMapCover {T : Type} (Z : PlaneConfiguration T) (a d : ℂ[X]) : Type :=
  {w : PuncturedLine Z × ℂ // (a - C w.1.1 * d).eval w.2 = 0}
def RationalMapCover.pr {T : Type} (Z : PlaneConfiguration T) (a d : ℂ[X]) : C(RationalMapCover Z a d, PuncturedLine Z) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
def F1 : Prop := Base → EquivariantTuples.EquivarianceFacts → ∀ (B : Fam) (K : Type) [Field K] [IsAlgClosed K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → (∀ n, Q ι σ E n) → ∀ (T : Type) [Finite T] [Nontrivial T] (Z : T ↪ K) (a d : K[X]), IsCoprime a d →
  ∀ (x y : RationalMapCover (cf ι Z) (a.map ι) (d.map ι)) (x' y' : RationalMapCover (cf σ Z) (a.map σ) (d.map σ)) (r s : K),
    x.1.2 = ι r → x'.1.2 = σ r → y.1.2 = ι s → y'.1.2 = σ s → (P x y).Nonempty ∧ ∀ p ∈ P x y, ∃ p' ∈ P x' y',
      E _ (profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) p) = profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) p'
def F2 : Prop := Base → ∀ (Z Y T : Type) [TopologicalSpace Z] [TopologicalSpace Y] [Finite T] (τ : C(Z, PlaneConfiguration T))
  (a d : Z → ℂ[X]) (n : ℕ), (∀ k, Continuous (fun z => (a z).coeff k) ∧ Continuous fun z => (d z).coeff k) →
  (∀ w : PuncturedLineFamily τ, (a w.1.1 - C w.1.2 * d w.1.1).natDegree = n ∧ (a w.1.1 - C w.1.2 * d w.1.1).Separable) →
  ∀ (w w' : C(Z, PuncturedLineFamily τ)) (c : ℂ) (f : C(Y, Z)) (ρ : C(Y, ℂ)), (∀ z, PuncturedLineFamily.pr τ (w z) = z) → (∀ z, PuncturedLineFamily.pr τ (w' z) = z) →
    (∀ z, (a z - C (w z).1.2 * d z).eval c = 0) → (∀ y, (a (f y) - C (w' (f y)).1.2 * d (f y)).eval (ρ y) = 0) →
  ∀ (y y' : Y) (x₀ x₁ : RationalMapCover (τ (f y)) (a (f y)) (d (f y))) (x₀' : RationalMapCover (τ (f y')) (a (f y')) (d (f y'))) (e : PuncturedLine (τ (f y'))),
    PuncturedLineFamily.fib τ _ x₀.1.1 = w (f y) → PuncturedLineFamily.fib τ _ x₁.1.1 = w' (f y) → PuncturedLineFamily.fib τ _ x₀'.1.1 = w (f y') → PuncturedLineFamily.fib τ _ e = w' (f y') →
    x₀.1.2 = c → x₀'.1.2 = c → x₁.1.2 = ρ y → ∀ q ∈ P y y', ∀ b ∈ P x₀ x₁, ∀ β' ∈ P x₀'.1.1 e,
      profinitePathMap w' (profinitePathMap f q) * profinitePathMap (PuncturedLineFamily.fib τ _) (profinitePathMap (RationalMapCover.pr _ _ _) b) = profinitePathMap (PuncturedLineFamily.fib τ _) β' * profinitePathMap w (profinitePathMap f q) →
      (∃ x₁', x₁'.1.1 = e ∧ ∃ b' ∈ P x₀' x₁', profinitePathMap (RationalMapCover.pr _ _ _) b' = β') ∧
      ∀ x₁', x₁'.1.1 = e → (∃ b' ∈ P x₀' x₁', profinitePathMap (RationalMapCover.pr _ _ _) b' = β') → x₁'.1.2 = ρ y'
def EndomorphismParameterChoice : Prop := Base → EquivariantTuples.EquivarianceFacts → B1 → B2 → B3 → F1 → F2 → EndomorphismStatement
end ProfiniteEndomorphisms

namespace TowerInjectivity
def WindingOfPointRatio : Prop := ∀ (I : Type) [Finite I] [Nontrivial I] (w : I), ∃ χ : G (M (Option I)) →ₜ* ProfiniteInt₃,
  ∀ a g i, IsClusterTwist {none, some i} a g → (i = w → χ g = Hat.of (Multiplicative.ofAdd 1)) ∧ (i ≠ w → χ g = 1)
def GenerationByOpenCover : Prop := ∀ (X κ : Type) [TopologicalSpace X] (U : κ → Set X) (x : X) (H : Subgroup (G X)),
  (∀ k, IsOpen (U k) ∧ x ∈ U k) → (⋃ k, U k) = Set.univ → (∀ k l, IsPathConnected (U k ∩ U l)) →
  (∀ k (p : Path x x), (∀ s, p s ∈ U k) → cls p ∈ H) → ∀ p : Path x x, cls p ∈ H
def PuncturedConvexSetLoops : Prop := ∀ (U : Set ℂ) (z : ℂ) (b : ↥(U \ {z})) (γ : Path b b), Convex ℝ U →
  (∀ s : unitInterval, (γ s).1 = z + unitCirclePoint₂ s * (b.1 - z)) → ∀ p : Path b b, cls p ∈ Subgroup.zpowers (cls γ)
def ST : Prop := ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ a : M (Option I), ∃ c T : I → G (M (Option I)),
  (∀ i, IsClusterTwist {none, some i} a (c i)) ∧ (∀ w, IsClusterTwist {some w}ᶜ a (T w)) ∧ (∀ i w, i ≠ w → Commute (c i) (T w)) ∧
  ∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .some) g = 1 → g ∈ (Subgroup.closure (Set.range c)).topologicalClosure
def HS : Prop := Base → GenerationByOpenCover → PuncturedConvexSetLoops → ST
def LargeLoopCentraliser : Prop := Base → ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ (w : I) (a : M (Option I)) (T : G (M (Option I))),
  IsClusterTwist {some w}ᶜ a T → ∀ y ∈ ProfiniteFundamentalGroup a, Commute y T → profinitePathMap (fg .some) y = 1 →
    profinitePathMap (fg (Function.Embedding.subtype (· ≠ w)).optionMap) y = 1 → y = 1
structure Hy {I : Type} (a : M (Option I)) (β : G (M (Option I)) → G (M (Option I))) : Prop where
  maps : Set.MapsTo β (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a)
  cont : ContinuousOn β (ProfiniteFundamentalGroup a)
  mul : ∀ g ∈ ProfiniteFundamentalGroup a, ∀ h ∈ ProfiniteFundamentalGroup a, β (g * h) = β g * β h
  bel : ∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .some) (β g) = profinitePathMap (fg .some) g
  cuspCondition₂ : ∀ i g, IsClusterTwist {none, some i} a g → ∃ c ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹
def I1 : Prop := Base → WindingOfPointRatio → ST → ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ (a : M (Option I)) β, Hy a β →
  ∀ i x, IsClusterTwist {none, some i} a x → ∃ p ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .some) p = 1 ∧ ∀ d ∈ ProfiniteFundamentalGroup a, Commute d x → β d = p * d * p⁻¹
def I2 : Prop := Base → WindingOfPointRatio → ST → I1 → ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ (a : M (Option I)) β, Hy a β →
  ∀ w : I, ∃ p ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .some) p = 1 ∧ ∀ g ∈ ProfiniteFundamentalGroup a,
    profinitePathMap (fg (Function.Embedding.subtype (· ≠ w)).optionMap) (β g) =
      profinitePathMap (fg (Function.Embedding.subtype (· ≠ w)).optionMap) (p * g * p⁻¹)
def I3 : Prop := Base → WindingOfPointRatio → ST → LargeLoopCentraliser → I1 → I2 → ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → ∀ (a : M (Option I)) β,
  Hy a β → ∃ c ∈ ProfiniteFundamentalGroup a, ∀ g ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹
def InjectivityInduction : Prop := Base → WindingOfPointRatio → ST → LargeLoopCentraliser → I1 → I2 → I3 → TowerInjectivityStatement
end TowerInjectivity
end PadicSections.GrothendieckTeichmullerTheory
