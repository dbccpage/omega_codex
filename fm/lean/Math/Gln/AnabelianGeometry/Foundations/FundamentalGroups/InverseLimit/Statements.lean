import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement

noncomputable section

namespace PadicSections
namespace G
namespace InverseLimitStatements

open B FrattiniFrame LabelledGroupData DatumProjection LevelPointProjections

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def initialPlaces (w : ℕ → HPlace k L) : (N : ℕ) → Fin N → HPlace k L
  | 0 => Fin.elim0
  | N + 1 => Fin.snoc (α := fun _ => HPlace k L) (initialPlaces w N) (w N)

def TrH {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) {n s : ℕ}
    {Q : Type} [Group Q] (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (P : Fin s → HPlace k L) (S' : Fin n → HPlace k' L') (nuS' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Q)
    (ze' : k') (P' : Fin s → HPlace k' L') (thK : k ≃+* k') (thL : L ≃+* L') (th : A ≃+* A') :
    Prop :=
  (∀ c, thL (algebraMap k L c) = algebraMap k' L' (thK c)) ∧
  (∀ x, th (algebraMap L A x) = algebraMap L' A' (thL x)) ∧
  (∀ c (x : L), x ∈ (S c).1 ↔ thL x ∈ (S' c).1) ∧
  (∀ a (x : L), x ∈ (P a).1 ↔ thL x ∈ (P' a).1) ∧
  thK ze = ze' ∧
  ∃ q : Q, ∀ (g : towerGaloisGroup₂ k L A l (Set.range S)) (g' : towerGaloisGroup₂ k' L' A' l (Set.range S')),
    (∀ (y : twT k L A l (Set.range S)) (y' : twT k' L' A' l (Set.range S')),
      (y' : A') = th (y : A) → ((g' y' : twT _ _ _ _ _) : A') = th ((g y : twT _ _ _ _ _) : A)) →
    nuS' g' = q * nuS g * q⁻¹

variable (k L) in
def InverseLimitCurveHypotheses (A : Type) [Field A] [Algebra L A] (p l m b : ℕ) {n : ℕ} {Q : Type} [Group Q]
    (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (w : ℕ → HPlace k L) : Prop :=
  CharP k p ∧ Function.Injective w ∧ (∀ a c, w a ≠ S c) ∧ Set.range S ∪ Set.range w = Set.univ ∧
    ∀ N, FramedObjectHypotheses (A := A) l m b S nuS ze (initialPlaces w N)

def piN (A : Type) [Field A] [Algebra L A] (l m b : ℕ) {n : ℕ} {Q : Type} [Group Q]
    (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (w : ℕ → HPlace k L) (N : ℕ) :
    (dat k L A l m b (m + N + 1) S nuS ze (initialPlaces w (N + 1))).Gp →*
      (dat k L A l m b (m + N) S nuS ze (initialPlaces w N)).Gp :=
  (piPt k L A l m b (m + N) S nuS ze (initialPlaces w N) (w N)).comp
    (piLev k L A l m b (m + N) S nuS ze (initialPlaces w (N + 1)))

def FirstStepStatement : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (p l m b n n0 : ℕ)
    (Q : Type) [Group Q] (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (w : ℕ → HPlace k L) (S' : Fin n → HPlace k' L') (nuS' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Q)
    (ze' : k') (w' : ℕ → HPlace k' L'),
    InverseLimitCurveHypotheses k L A p l m b S nuS ze w → InverseLimitCurveHypotheses k' L' A' p l m b S' nuS' ze' w' →
    (∀ N, n0 ≤ N → (IsoSet (dat k L A l m b (m + N) S nuS ze (initialPlaces w N))
      (dat k' L' A' l m b (m + N) S' nuS' ze' (initialPlaces w' N))).Nonempty) →
    ∃ e : ∀ N, (dat k L A l m b (m + N) S nuS ze (initialPlaces w N)).Gp ≃*
        (dat k' L' A' l m b (m + N) S' nuS' ze' (initialPlaces w' N)).Gp,
      (∀ N, n0 ≤ N → e N ∈ IsoSet (dat k L A l m b (m + N) S nuS ze (initialPlaces w N))
        (dat k' L' A' l m b (m + N) S' nuS' ze' (initialPlaces w' N))) ∧
      ∀ N, n0 ≤ N → ∀ x, e N (piN A l m b S nuS ze w N x) = piN A' l m b S' nuS' ze' w' N (e (N + 1) x)

def LimitIsomorphismStatement : Prop :=
  ∀ (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] [T2Space G']
    (H H' : ℕ → Type) [∀ N, Group (H N)] [∀ N, Group (H' N)]
    (pr : ∀ N, G →* H N) (pr' : ∀ N, G' →* H' N) (pi : ∀ N, H (N + 1) →* H N)
    (pi' : ∀ N, H' (N + 1) →* H' N) (e : ∀ N, H N ≃* H' N),
    (∀ N, Function.Surjective (pr N)) → (∀ N, Function.Surjective (pr' N)) →
    (∀ N, IsOpen ((pr N).ker : Set G)) → (∀ N, IsOpen ((pr' N).ker : Set G')) →
    (∀ N, pr N = (pi N).comp (pr (N + 1))) → (∀ N, pr' N = (pi' N).comp (pr' (N + 1))) →
    (⨅ N, (pr N).ker) = ⊥ → (⨅ N, (pr' N).ker) = ⊥ →
    (∀ N x, e N (pi N x) = pi' N (e (N + 1) x)) →
    ∃ al : G ≃ₜ* G', ∀ N g, pr' N (al g) = e N (pr N g)

end InverseLimitStatements
end G
end PadicSections
