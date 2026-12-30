import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open Polynomial R

def GaugesKeepFormGraph (B : Fam) {I J : Type} (c : G (M (Option I))) (c' : G (M J)) (a : Option I ↪ ℚ)
    (α β : J → ℚ) : Prop :=
  ∀ (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)), M J))
    (x : PuncturedLine (cf q0 (Function.Embedding.some.trans a))), Rep l (fun z j => α j * z.1 + β j) →
    x.1 = q0 (a none) → ∀ r ∈ ProfiniteFundamentalGroup x, ∃ r' ∈ ProfiniteFundamentalGroup x,
      tr B c c (profinitePathMap (inc _) r) = profinitePathMap (inc _) r' ∧ tr B c' c' (profinitePathMap l r) = profinitePathMap l r'

structure IsGaugeAtNonzeroTuples (B : Fam) (s : GaugeType ℚ) : Prop where
  mem : ∀ (K : Type) [Finite K] (a : K ↪ ℚ), (∀ i, a i ≠ 0) → s K a ∈ ProfiniteFundamentalGroup (pt q0 a)
  gaugeLiesOverOfNeZero : ∀ (K K' : Type) [Finite K] (j : K' ↪ K) (a : K ↪ ℚ), (∀ i, a i ≠ 0) →
    GaugeLiesOver B j (pt q0 a) (s K a) (s K' (j.trans a))
  lin : ∀ (K J : Type) [Finite K] [Finite J] [Nontrivial K] (a : Option K ↪ ℚ) (α β : J → ℚ)
    (η : J ↪ ℚ), (∀ i, a i ≠ 0) → (∀ j, η j = α j * a none + β j) → (∀ j, 0 < α j) →
    (∀ j l, RationalScalarCondition (3 * (α j + α l)) ∧ RationalScalarCondition (α j - α l) ∧
      ∃ i, (α j + α l) * a (some i) + (β j + β l) = 0) → GaugesKeepFormGraph B (s _ a) (s J η) a α β

def GaugePermutesFibreGroup : Prop := ∀ m B, Sys m B → ∀ (I : Type) [Finite I] [Nontrivial I] (a : PlaneConfiguration I) (x : PuncturedLine a),
  ∀ c ∈ ProfiniteFundamentalGroup (inc a x), Set.BijOn (tr B c c) (profinitePathMap (inc a) '' ProfiniteFundamentalGroup x) (profinitePathMap (inc a) '' ProfiniteFundamentalGroup x)
def AffineChangeInvariance : Prop := ∀ (B : Fam) (I J : Type) c c' (a a' : Option I ↪ ℚ) (α β α' β' : J → ℚ)
  (D y e u v : ℚ), D ≠ 0 → e ≠ 0 → (∀ i, a' i = D * a i + y) →
  (∀ j, α j = e * (α' j * D) + u ∧ β j = e * (α' j * y + β' j) + v) →
  GaugesKeepFormGraph B c c' a α β → GaugesKeepFormGraph B c c' a' α' β'
def GaugeFilling : Prop := ∀ (B : Fam) (I I' J : Type) [Finite I] (j : I' ↪ I) c d c' (a : Option I ↪ ℚ)
  (α β : J → ℚ), GaugeLiesOver B j.optionMap (pt q0 a) c d → GaugesKeepFormGraph B c c' a α β →
  GaugesKeepFormGraph B d c' (j.optionMap.trans a) α β
def L2 : Prop := ∀ m B, Sys m B → (∃ s, IsLocalGauge B s) → ∃ s, IsGaugeAtNonzeroTuples B s
def LinearTupleGauge : Prop := ∀ B s, IsGaugeAtNonzeroTuples B s → ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I]
  (a : Option I ↪ ℚ) (α β : J → ℚ) (b : J ↪ ℚ), (∀ i, a i ≠ 0) → (∀ j, 0 < b j) →
  (∀ j, b j = α j * a none + β j) → ∃ N0 : ℕ, 0 < N0 ∧ ∀ (N : ℕ) (a' : Option I ↪ ℚ), 0 < N →
    N0 ∣ N → (∀ i, a' i = N * a i) → GaugesKeepFormGraph B (s _ a') (s J b) a α β
def AffineGaugeStatement : Prop := ∀ m B s, Sys m B → IsGaugeAtNonzeroTuples B s → ∀ (I : Type) [Finite I] (b b' : I ↪ ℚ),
  (∀ i, 0 < b i) → (∀ i, 0 < b' i) → pt q0 b = pt q0 b' → s I b = s I b'
def RationalGaugeExistence : Prop := ∀ m B s, Sys m B → IsGaugeAtNonzeroTuples B s → ∃ γ, IsCompatibleGauge q0 q0 B γ ∧
  ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (a : Option I ↪ ℚ) (α β : J → ℚ) (b : J ↪ ℚ),
    (∀ j, b j = α j * a none + β j) → GaugesKeepFormGraph B (γ _ a) (γ J b) a α β
def SimpleCollision : Prop := ∀ (I J : Type) [Finite I] [Finite J] (a : PlaneConfiguration I) (l : C(PuncturedLine a, M J)) (α β : J → ℂ)
  (u w : J) (t : ℂ) (x : PuncturedLine a), Rep l (fun z j => α j * z.1 + β j) → u ≠ w →
  (∀ j k, j ≠ k → (α j * t + β j = α k * t + β k ↔ ({j, k} : Set J) = {u, w})) →
  ∃ g ∈ ProfiniteFundamentalGroup x, IsClusterTwist {u, w} (l x) (profinitePathMap l g)
def TwoGeneralForms : Prop := ∀ (K : Type) [Field K] [CharZero K] (I J : Type) [Finite I] [Finite J] (S : I ↪ K)
  (h : J → K[X]) (u v : K), (∀ j, (h j).natDegree ≤ 1) → Col S h → u ∉ Set.range S →
  v ∉ Set.range S → ∃ (I' : Type) (_ : Finite I') (S' : I' ↪ K) (i : I ↪ I') (k : Fin 2 → K[X]),
    i.trans S' = S ∧ u ∉ Set.range S' ∧ v ∉ Set.range S' ∧ (∀ n, (k n).natDegree ≤ 1) ∧
    Col S' (Sum.elim k h) ∧ ∀ n j, ∃ t : K, ∀ p q : Fin 2 ⊕ J, p ≠ q →
      ((Sum.elim k h p).eval t = (Sum.elim k h q).eval t ↔
        ({p, q} : Set (Fin 2 ⊕ J)) = {.inr j, .inl n})
def LinearTupleLabelCondition : Prop := ∀ (I J : Type) [Finite I] [Finite J] (a : PlaneConfiguration I) (l : C(PuncturedLine a, M (Fin 2 ⊕ J)))
  (α β : Fin 2 ⊕ J → ℂ) (x : PuncturedLine a), Rep l (fun z j => α j * z.1 + β j) →
  (∀ n j, ∃ t : ℂ, ∀ p q, p ≠ q →
    (α p * t + β p = α q * t + β q ↔ ({p, q} : Set (Fin 2 ⊕ J)) = {.inr j, .inl n})) →
  ∀ z ∈ ProfiniteFundamentalGroup (l x), (∀ r ∈ ProfiniteFundamentalGroup x, Commute z (profinitePathMap l r)) → z = 1
def IsLinearOnLoops {K : Type} [Field K] (ι σ : K →+* ℂ) (E : Fam) : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (S : I ↪ K) (h : J → K[X]),
    (∀ j, (h j).natDegree ≤ 1) → ∀ (l : C(PuncturedLine (cf ι S), M J)) (l' : C(PuncturedLine (cf σ S), M J)),
      Rep l (fun z j => (h j).eval₂ ι z.1) → Rep l' (fun z j => (h j).eval₂ σ z.1) →
    ∀ (x : PuncturedLine (cf ι S)) (x' : PuncturedLine (cf σ S)), AreTwoPlacesOfElement ι σ x x' → ∀ p ∈ P x x, ∀ p' ∈ P x' x',
      E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' → E J (profinitePathMap l p) = profinitePathMap l' p'
def PartnerCommutationStatement : Prop := ∀ (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam), Pre ι σ E B →
  IsLinearOnLoops ι σ E → Q ι σ E 1

def rationalGaugeClauseOne : Prop := Base → GaugePushforward → GaugePermutesFibreGroup
def rationalGaugeClauseTwo : Prop := Base → GaugeFilling
def lL2 : Prop := GaugePermutesFibreGroup → AffineChangeInvariance → L2
def rationalGaugeClauseThree : Prop := AffineChangeInvariance → GaugeFilling → LinearTupleGauge
def rationalGaugeClauseFour : Prop := Base → GaugePushforward → GaugePermutesFibreGroup → LinearTupleGauge → AffineGaugeStatement
def rationalGaugeClauseFive : Prop := AffineChangeInvariance → LinearTupleGauge → AffineGaugeStatement → RationalGaugeExistence
def rationalGaugeClauseSix : Prop := Base → SimpleCollision
def rationalGaugeClauseSeven : Prop := RankOrderedLabelCondition → SimpleCollision → LinearTupleLabelCondition
def lPQ : Prop := Base → EquivariantTuples.RootsDescendAlongEmbedding → EquivariantTuples.PartnersExist → TwoGeneralForms → LinearTupleLabelCondition → PartnerCommutationStatement
def rationalGaugeClauseEight : Prop := Base → StructureGaugeEquivalence → L2 → RationalGaugeExistence → PartnerCommutationStatement → UniformizationStatementF

theorem rationalGauge_of_clauses (b : Base) (pu : GaugePushforward) (ge : StructureGaugeEquivalence) (zl : RankOrderedLabelCondition) (rp : EquivariantTuples.RootsDescendAlongEmbedding) (pa : EquivariantTuples.PartnersExist) (ra : AffineChangeInvariance)
    (gn : TwoGeneralForms) (ke : rationalGaugeClauseOne) (fl : rationalGaugeClauseTwo) (l2 : lL2) (ln : rationalGaugeClauseThree) (af : rationalGaugeClauseFour) (ga : rationalGaugeClauseFive) (sc : rationalGaugeClauseSix)
    (zc : rationalGaugeClauseSeven) (pq : lPQ) (rg : rationalGaugeClauseEight) : UniformizationStatementF :=
  have hn := ln ra (fl b)
  rg b ge (l2 (ke b pu) ra) (ga ra hn (af b pu (ke b pu) hn)) (pq b rp pa gn (zc zl (sc b)))

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
