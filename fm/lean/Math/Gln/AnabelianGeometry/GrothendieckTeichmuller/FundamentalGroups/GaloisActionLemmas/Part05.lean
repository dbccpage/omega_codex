import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

section
variable {K : Type} [Field K] (ι σ : K →+* ℂ) (E : Fam) {I J : Type}

def AreTwoPlacesOfElement {S : I ↪ K} (x : PuncturedLine (cf ι S)) (x' : PuncturedLine (cf σ S)) : Prop := ∃ u, x.1 = ι u ∧ x'.1 = σ u

def IsEquivariantTuple (S : I ↪ K) (h : J → K[X]) : Prop :=
  ∀ (l : C(PuncturedLine (cf ι S), M J)) (l' : C(PuncturedLine (cf σ S), M J)),
    Rep l (fun z j => (h j).eval₂ ι z.1) → Rep l' (fun z j => (h j).eval₂ σ z.1) →
  ∀ (u v : K) (x y : PuncturedLine (cf ι S)) (x' y' : PuncturedLine (cf σ S)),
    x.1 = ι u → y.1 = ι v → x'.1 = σ u → y'.1 = σ v →
  ∀ p ∈ P x y, ∀ p' ∈ P x' y',
    E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' → E J (profinitePathMap l p) = profinitePathMap l' p'

def Col (S : I ↪ K) (h : J → K[X]) : Prop :=
  ∀ j k, j ≠ k → h j ≠ h k ∧ (h j - h k).Splits ∧ ∀ r, (h j - h k).IsRoot r → r ∈ Set.range S

def WeaklyEquivariant (Cs : Set K[X]) : Prop :=
  ∀ (J : Type) [Finite J] (h : J → K[X]), (∀ j, h j ∈ Cs) → Function.Injective h →
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K), Col S h ∧ IsEquivariantTuple ι σ E S h
end

namespace EquivariantTuples
def RootsDescendAlongEmbedding : Prop := ∀ (K : Type) [Field K] (ι : K →+* ℂ) (I J : Type) (S : I ↪ K) (h : J → K[X]) [Finite I],
  Col S h ↔ ∃ l : C(PuncturedLine (cf ι S), M J), Rep l (fun z j => (h j).eval₂ ι z.1)
def PartnersExist : Prop := Base → ∀ (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ (I : Type) [Finite I] [Nontrivial I] (S : I ↪ K) (x y : PuncturedLine (cf ι S)) (x' y' : PuncturedLine (cf σ S)),
    AreTwoPlacesOfElement ι σ x x' → AreTwoPlacesOfElement ι σ y y' →
    (∀ p ∈ P x y, ∃! p', p' ∈ P x' y' ∧ E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p') ∧
    ∀ p' ∈ P x' y', ∃ p ∈ P x y, E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p'
def EquivarianceMonotone : Prop := Base → RootsDescendAlongEmbedding → ∀ (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ (I J : Type) [Finite I] [Finite J] (S : I ↪ K) (h : J → K[X]),
    (∀ (I0 : Type) (j : I0 ↪ I), Col (j.trans S) h → IsEquivariantTuple ι σ E (j.trans S) h → IsEquivariantTuple ι σ E S h) ∧
    (∀ (J0 : Type) (k : J0 ↪ J), Col S h → IsEquivariantTuple ι σ E S h → IsEquivariantTuple ι σ E S (h ∘ k)) ∧
    ((∀ j, h j = X ∨ ∃ i, h j = C (S i)) → IsEquivariantTuple ι σ E S h)
def PartnerSquare : Prop := Base → ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] [Nontrivial I] (τ : C(Z, PlaneConfiguration I))
  (w w' : C(Z, PuncturedLineFamily τ)), (∀ z, PuncturedLineFamily.pr τ (w z) = z) → (∀ z, PuncturedLineFamily.pr τ (w' z) = z) →
  ∀ (z z' : Z) (x y : PuncturedLine (τ z)) (x' y' : PuncturedLine (τ z')), PuncturedLineFamily.fib τ z x = w z → PuncturedLineFamily.fib τ z y = w' z →
    PuncturedLineFamily.fib τ z' x' = w z' → PuncturedLineFamily.fib τ z' y' = w' z' → ∀ q ∈ P z z', ∀ β ∈ P x y, ∃ β' ∈ P x' y',
      profinitePathMap w' q * profinitePathMap (PuncturedLineFamily.fib τ z) β = profinitePathMap (PuncturedLineFamily.fib τ z') β' * profinitePathMap w q
def SectionsFromFibres : Prop := Base → RootsDescendAlongEmbedding → PartnersExist → PartnerSquare → ∀ (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ (I T J : Type) [Finite I] [Finite T] [Finite J] [Nontrivial I] [Nontrivial T] (S : I ↪ K) (τ : T → K[X])
    (w κ : K[X]) (φ : J → K[X][X]),
    Col S (fun o : Option T => o.elim w τ) → Col S (fun o : Option T => o.elim κ τ) →
    (∀ ρ ∈ ({ι, σ} : Set (K →+* ℂ)), ∀ z p : ℂ, z ∉ Set.range (ρ ∘ S) → (∀ t, p ≠ (τ t).eval₂ ρ z) →
      Function.Injective fun j => ((φ j).map (mapRingHom ρ)).evalEval z p) →
    IsEquivariantTuple ι σ E S (fun o : Option T => o.elim w τ) → IsEquivariantTuple ι σ E S (fun o : Option T => o.elim κ τ) →
    IsEquivariantTuple ι σ E S (fun j => (φ j).eval κ) →
    (∀ (u : K) (F : T ↪ K), u ∉ Set.range S → (∀ t, F t = (τ t).eval u) →
      IsEquivariantTuple ι σ E F (fun j => (φ j).map (evalRingHom u))) →
    IsEquivariantTuple ι σ E S (fun j => (φ j).eval w)
def CuspLoopPartners : Prop := Base → ∀ m B, Sys m B → ∀ (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ (I : Type) [Finite I] [Nontrivial I] (S : I ↪ K) (x : PuncturedLine (cf ι S)) (x' : PuncturedLine (cf σ S)), AreTwoPlacesOfElement ι σ x x' →
  ∀ i g g', IsCuspLoop _ i x g → IsCuspLoop _ i x' g' →
    ∃ c ∈ ProfiniteFundamentalGroup x', E _ (profinitePathMap (inc _) g) = profinitePathMap (inc _) (c⁻¹ * lp g' m * c)
def FZ : Prop := Base → RootsDescendAlongEmbedding → StructureGaugeEquivalence → GaugeAtArcLimit → ∀ m B, Sys m B → ∀ (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → ∀ (I J : Type) [Finite I] [Finite J] (S : I ↪ K) (i : I) (h : J → K[X]) (ε : ℚ),
    Function.Injective (fun j => (h j).eval (S i)) →
    (∀ (L : Type) [Finite L] (g : L → K[X]), Function.Injective g →
      (∀ k, ∃ j, g k = h j ∨ g k = C ((h j).eval (S i))) → Col S g ∧ IsEquivariantTuple ι σ E S g) →
    (∀ k ≠ i, ‖(ε : ℂ)‖ < ‖ι (S k) - ι (S i)‖ ∧ ‖(ε : ℂ)‖ < ‖σ (S k) - σ (S i)‖) →
    ∀ (y : PuncturedLine (cf ι S)) (y' : PuncturedLine (cf σ S)) (z : Path y y) (z' : Path y' y'),
      (∀ s : unitInterval, (z s).1 = ι (S i) + ε * unitCirclePoint₂ s ∧ (z' s).1 = σ (S i) + ε * unitCirclePoint₂ s) →
    ∀ c ∈ ProfiniteFundamentalGroup y', E _ (profinitePathMap (inc _) (cls z)) = profinitePathMap (inc _) (c⁻¹ * lp (cls z') m * c) →
    ∀ (l' : C(PuncturedLine (cf σ S), M J)), Rep l' (fun z j => (h j).eval₂ σ z.1) → ∀ r r',
      Cv (fun s j => (h j).eval₂ ι (ι (S i) + ε * (1 - s))) r →
      Cv (fun s j => (h j).eval₂ σ (σ (S i) + ε * (1 - s))) r' → E J r = r' * profinitePathMap l' c
def WeakImpliesStrongEquivariance : Prop := Base → RootsDescendAlongEmbedding → PartnersExist → EquivarianceMonotone → CuspLoopPartners → FZ → StructureGaugeEquivalence → GaugeAtArcLimit → ∀ m B, Sys m B →
  ∀ (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ Cs : Set K[X], (∀ c, C c ∈ Cs) → WeaklyEquivariant ι σ E Cs → EquivariantOnPolynomialClass ι σ E Cs
structure EquivarianceFacts : Prop where
  rp : RootsDescendAlongEmbedding
  mo : EquivarianceMonotone
  pa : PartnersExist
  sq : PartnerSquare
  gp : SectionsFromFibres
def Q1 : Prop := Base → EquivarianceFacts → ∀ (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  ∀ n, 0 < n → (∀ p : K[X], p.natDegree ≤ n + 1 → p.Splits) → Q ι σ E n →
    WeaklyEquivariant ι σ E {h | h = X ^ (n + 1) ∨ h.natDegree ≤ n}
def Q2 : Prop := Base → EquivarianceFacts → ∀ (B : Fam) (F K : Type) [Field F] [Field K] [Algebra F K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → ∀ (V : Submodule F K[X]) (w : K[X]), w ∉ V → (∀ c, C c ∈ V) →
    (∀ (y : F), ∀ e ∈ V, (y • w + e).Splits) →
    EquivariantOnPolynomialClass ι σ E {h | ∃ (y : F) (b : K), h = y • X + C b} → WeaklyEquivariant ι σ E {h | h = w ∨ h ∈ V} →
    WeaklyEquivariant ι σ E {h | ∃ y : F, ∃ e ∈ V, h = y • w + e}
def SlopePolynomials (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (α : K) (n : ℕ) : Set K[X] :=
  {h | ∃ (a : F[X]) (b : K), a.natDegree ≤ n ∧ h = C (aeval α a) * X + C b}
def E1 : Prop := Base → EquivarianceFacts → ∀ (B : Fam) (F K : Type) [Field F] [Field K] [Algebra F K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → ∀ (α : K) (n : ℕ), n + 1 < (minpoly F α).natDegree →
    (∀ p : F[X], p.natDegree ≤ n + 1 → p.Splits) → EquivariantOnPolynomialClass ι σ E (AdjoinPolynomialClass F α) → EquivariantOnPolynomialClass ι σ E (SlopePolynomials F α n) →
    WeaklyEquivariant ι σ E {h | h = C (α ^ (n + 1)) * X ∨ h ∈ SlopePolynomials F α n}
def EquivarianceConclusion : Prop := Base → EquivarianceFacts → CuspLoopPartners → FZ → WeakImpliesStrongEquivariance → StructureGaugeEquivalence → GaugeAtArcLimit → Q1 → Q2 → TeichmullerClauseB
def GaloisActionAuxStatement : Prop := Base → EquivarianceFacts → CuspLoopPartners → FZ → WeakImpliesStrongEquivariance → StructureGaugeEquivalence → GaugeAtArcLimit → E1 → Q2 → InverseLimitImplication
end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
