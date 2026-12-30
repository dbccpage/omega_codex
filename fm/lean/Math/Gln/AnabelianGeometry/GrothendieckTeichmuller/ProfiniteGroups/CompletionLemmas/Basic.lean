import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
def FreenessUniversalProperty₂ : Prop := ∀ (P Q ι : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (x : ι → P),
  Set.range (fr x) = cl (Set.range x) ∧
  (Free x → ∀ y : ι → Q, ∃ f : cl (Set.range x) →ₜ* Q, ∀ i h, f ⟨x i, h⟩ = y i) ∧
  (∀ f : P →ₜ* Q, Free (f ∘ x) ↔ Free x ∧ Set.InjOn f (cl (Set.range x))) ∧
  (Free x → ∀ (κ : Type) (j : κ ↪ ι), Free (x ∘ j)) ∧
  (Finite ι → Free x → ∀ y : ι → P, cl (Set.range y) = cl (Set.range x) → Free y) ∧
  (Free x → Function.Injective (FreeGroup.lift x))
def AbelianisationByDegrees : Prop := ∀ (P ι : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] [Finite ι] (x : ι → P)
    (d : ι → (cl (Set.range x) →ₜ* ProfiniteInt₃)), (∀ i h, d i ⟨x i, h⟩ = zi 1) →
  (∀ i k h, i ≠ k → d i ⟨x k, h⟩ = 1) →
  ∀ p, p.1 ∈ dr (cl (Set.range x)) ↔ ∀ i, d i p = 1
def InIndexRange (A : ℕ × ℕ) (i : ℕ) : Prop := A.1 ≤ i ∧ i < A.2
structure CommutingIntervalTwists {P : Type} [Group P] (n : ℕ) (x : ℕ → P) (L : List (ℕ × ℕ)) (t : ℕ × ℕ → P) : Prop where
  le : ∀ A ∈ L, A.2 ≤ n
  lam : ∀ A ∈ L, ∀ B ∈ L, (∀ i, InIndexRange A i → InIndexRange B i) ∨ (∀ i, InIndexRange B i → InIndexRange A i) ∨ ∀ i, InIndexRange A i → ¬InIndexRange B i
  cm : ∀ A ∈ L, ∀ B ∈ L, Commute (t A) (t B)
  ins : ∀ A ∈ L, ∀ i, InIndexRange A i → Commute (t A * seg x A.1 A.2) (x i)
  out : ∀ A ∈ L, ∀ i < n, ¬InIndexRange A i → Commute (t A) (x i)
def VariationPositivity : Prop := ∀ (κ ε : Type) [Fintype κ] [Fintype ε] (γ : ε → κ → ℤ)
    (c : ε → (κ → ℤ) →ₗ[ℤ] ℤ) (w : ε → ℤ) (B : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) →ₗ[ℤ] ℤ) (ψ : (κ → ℤ) →ₗ[ℤ] ℤ),
  (∀ e, 0 < w e) → (∀ p e, B p (γ e) = c e p) → (∀ p, (∀ e, c e p = 0) → ψ p = 0) →
  ∃ d : ℤ, 0 < d ∧ ∀ p, (∀ k, d ∣ ∑ e, w e * c e p * γ e k) → 2 ∣ ψ p
open Classical in
def FixedDiscreteCore : Prop := ∀ (n N : ℕ) (H : Type) [Group H] [Finite H] (π : FreeGroup (Fin n) →* H)
    (x : ℕ → FreeGroup (Fin n)) (L : List (ℕ × ℕ)) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (V : Subgroup H), (∀ i : Fin n, x i = .of i) → 0 < N → (∀ h : H, h ^ N = 1) →
  (∀ A ∈ L, A.2 ≤ n) → (∀ A ∈ L, ∀ B ∈ L,
    (∀ i, InIndexRange A i → InIndexRange B i) ∨ (∀ i, InIndexRange B i → InIndexRange A i) ∨ ∀ i, InIndexRange A i → ¬InIndexRange B i) →
  (∀ i < n, φ (x i) = (((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod)⁻¹ * x i *
    ((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod) →
  (∀ i < n, π (x i) ∈ V ∨ ∃ A ∈ L, InIndexRange A i ∧ π (seg x A.1 A.2) ∈ V) →
  ∃ K : Subgroup (FreeGroup (Fin n)), K.Normal ∧ K.FiniteIndex ∧ ∀ p, p⁻¹ * φ p ∈ K → π p ∈ V
def CocycleExistence₂ : Prop := ∀ (P ι : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (x : ι → P)
    (U : Subgroup P), Free x → OpenIn U (cl (Set.range x)) → ∀ r : ι → P ⧸ U → ProfiniteInt₃,
  ∃ c : cl (Set.range x) → cl (Set.range x) → ProfiniteInt₃, (∀ v, Continuous fun p => c p v) ∧
    (∀ p q v, c (p * q) v = c p (q * v) * c q v) ∧ (∀ p v u, u.1 ∈ U → c p (v * u) = c p v) ∧
    ∀ i h v, c ⟨x i, h⟩ v = r i v.1
def MultiTwistFixedPointsDisc : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (n : ℕ) (x : ℕ → P)
    (L : List (ℕ × ℕ)) (t : ℕ × ℕ → P) (V : Subgroup P) (k : ℕ),
  Free (fun i : Fin n => x i) → CommutingIntervalTwists n x L t → IsClosed (V : Set P) → 0 < k →
  (∀ i < n, x i ∈ V ∨ ∃ A ∈ L, InIndexRange A i ∧ seg x A.1 A.2 ∈ V) →
  ∀ p ∈ cl (x '' Set.Iio n), Commute ((L.map t).prod ^ k) p → p ∈ V
def MultiTwistFixedPointsSphere : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (n : ℕ) (x : ℕ → P)
    (L : List (ℕ × ℕ)) (t : ℕ × ℕ → P) (V : Subgroup P) (k e : ℕ),
  Free (fun i : Fin n => x (i + 1)) → seg x 0 (n + 1) = 1 → CommutingIntervalTwists (n + 1) x L t →
  IsClosed (V : Set P) → 0 < k → e ≤ n → (∀ A ∈ L, ¬InIndexRange A e) →
  (∀ i ≤ n, i ≠ e → x i ∈ V ∨ ∃ A ∈ L, InIndexRange A i ∧ seg x A.1 A.2 ∈ V) →
  ∀ p ∈ cl (x '' Set.Iic n), Commute ((L.map t).prod ^ k) p → p ∈ V
def BasisElementCentraliserFacts : Prop := ∀ (P ι : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] [Finite ι] (x : ι → P),
  Free x → ∀ p ∈ cl (Set.range x),
  (∀ i (k : ℕ), 0 < k → p * x i ^ k * p⁻¹ ∈ cl {x i} → p ∈ cl {x i}) ∧
  (∀ i j, i ≠ j → ∀ q ∈ cl {x i}, p * q * p⁻¹ ∈ cl {x j} → q = 1) ∧
  (Nontrivial ι → ∀ U, OpenIn U (cl (Set.range x)) → (∀ u ∈ U, Commute p u) → p = 1)
def IsCuspWidth {P : Type} [Group P] (U : Subgroup P) (y v : P) (e : ℕ) : Prop :=
  0 < e ∧ v⁻¹ * y ^ e * v ∈ U ∧ ∀ e' , 0 < e' → v⁻¹ * y ^ e' * v ∈ U → e ≤ e'
def Same {P : Type} [Group P] (U : Subgroup P) (y v w : P) : Prop := ∃ e : ℕ, w⁻¹ * y ^ e * v ∈ U
def Q1 : Prop := ∀ (P ι : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (x : ι → P) (U : Subgroup P),
  Free x → OpenIn U (cl (Set.range x)) → ∀ ρ : ι → P → ProfiniteInt₃,
  (∀ i, ∀ v ∈ cl (Set.range x), ∀ w ∈ cl (Set.range x), Same U (x i) v w → ρ i v = ρ i w) →
  ∃ θ : U →ₜ* ProfiniteInt₃, ∀ i, ∀ v ∈ cl (Set.range x), ∀ e (h : IsCuspWidth U (x i) v e), θ ⟨_, h.2.1⟩ = ρ i v
def Q2 : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (n : ℕ) (x : ℕ → P)
    (U : Subgroup P) (R : List (ℕ × P)) (y : ℕ × P → U),
  Free (fun i : Fin n => x (i + 1)) → seg x 0 (n + 1) = 1 → OpenIn U (cl (x '' Set.Iic n)) →
  R.Nodup → (∀ c ∈ R, c.1 ≤ n ∧ c.2 ∈ cl (x '' Set.Iic n) ∧
    ∃ e, IsCuspWidth U (x c.1) c.2 e ∧ (y c).1 = c.2⁻¹ * x c.1 ^ e * c.2) →
  (∀ i ≤ n, ∀ v ∈ cl (x '' Set.Iic n), ∃! w, (i, w) ∈ R ∧ Same U (x i) v w) →
  ∀ ρ : ℕ × P → ProfiniteInt₃, (∃ θ : U →ₜ* ProfiniteInt₃, ∀ c ∈ R, θ (y c) = ρ c) ↔ (R.map ρ).prod = 1
def PairDeterminedByOuterClass : Prop := ∀ m f, IsGrothendieckTeichmullerPair m f → P1.IsTwoMulAddOneUnit m ∧ ∀ m' f' c, IsGrothendieckTeichmullerPair m' f' →
  (∀ w, act m' f' w = c * act m f w * c⁻¹) → m = m' ∧ f = f'
def OuterClassStatement : Prop := PairDeterminedByOuterClass → GrothendieckTeichmullerFact2
structure All : Prop where
  freenessUniversalProperty : FreenessUniversalProperty₂
  fab : AbelianisationByDegrees
  fx0 : MultiTwistFixedPointsDisc
  fx1 : MultiTwistFixedPointsSphere
  cx : BasisElementCentraliserFacts
  cocycleExistence₃ : CocycleExistence₂
  q1 : Q1
  q2 : Q2
  uf0 : PairDeterminedByOuterClass
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
