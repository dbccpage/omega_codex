import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCertClause
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace MaxContactFunctor

theorem isOrderRedSpec_of_facts
    (hinv : IsoInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → Principalization.{u})
    (L L' : Principalization.{u})
    (hdimlink : ∀ a b : ℕ, a < b → P b → Q a)
    (hlow : IsMaxOrderRedSpec Q L L')
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec P j (A j) L)
    (hstar : StarFacts hinv P A)
    (hdes : DescentFacts hinv P A L) :
    IsOrderRedSpec P (mainFunctor hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, base_change_strict := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, resolves := ?_, smooth_pullback := ?_,
      smooth_pullback_strict := ?_, trivial_of_coSupport_empty := ?_ }
  · intro T hv hdim hO i hi
    exact mainFunctor_cert hinv P A L hstar hdes T hv hdim
      ((MarkedTriple.orderBounded_iff T).mp hO) i hi
  · intro T hv hdim hO K _ _ f E' hBE hV' hP' hO'
    have hord' : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
        orderAt ((T.baseChange K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedTriple.orderBounded_iff ((T.baseChange K f).withBoundary E')).mp hO' x
      rwa [MarkedTriple.withBoundary_mult, MarkedTriple.baseChange_mult] at h
    exact hdes.base_change T hv hdim ((MarkedTriple.orderBounded_iff T).mp hO) K f E' hBE hV'
      hP' hord'
  · intro T hv hdim hO K _ _ f E' hBE hV' hP' hO'
    have hord' : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
        orderAt ((T.baseChange K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedTriple.orderBounded_iff ((T.baseChange K f).withBoundary E')).mp hO' x
      rwa [MarkedTriple.withBoundary_mult, MarkedTriple.baseChange_mult] at h
    exact hdes.base_change_strict T hv hdim ((MarkedTriple.orderBounded_iff T).mp hO) K f E' hBE
      hV' hP' hord'
  · intro T hv hdim hO hbdry hmult Y q e _ hq hsm J hJv hJd hJi
    exact mainFunctor_isPushforwardSeq hinv P Q A L L' hstar hdes hdiv hlow hdimlink T hv hdim hO
      hbdry hmult Y q e hq hsm J hJv hJd hJi
  · intro T hv hdim hO i hi x
    exact orderAt_le_mult hinv P A L hdes T hv hdim ((MarkedTriple.orderBounded_iff T).mp hO) i hi x
  · intro T hv hdim hO i hi
    exact center_support_nonempty hinv P A L hstar hdes T hv hdim
      ((MarkedTriple.orderBounded_iff T).mp hO) i hi
  · intro T hv hdim hO
    exact mainFunctor_resolves hinv P A L hstar hdes T hv hdim
      ((MarkedTriple.orderBounded_iff T).mp hO)
  · intro T hv hdim hO Y q g _ hq E' hBE hV' hP' hO'
    have hmult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (MarkedTriple.withBoundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullbackAlong_mult Y q g)
    have hord' : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedTriple.orderBounded_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hO' x
      rwa [hmult] at h
    exact hdes.smooth_pullback T hv hdim ((MarkedTriple.orderBounded_iff T).mp hO) Y q g hq E' hBE
      hV' hP' hord'
  · intro T hv hdim hO Y q g _ _ hq E' hBE hV' hP' hO'
    have hmult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (MarkedTriple.withBoundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullbackAlong_mult Y q g)
    have hord' : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedTriple.orderBounded_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hO' x
      rwa [hmult] at h
    exact hdes.smooth_pullback_strict T hv hdim ((MarkedTriple.orderBounded_iff T).mp hO) Y q g hq
      E' hBE hV' hP' hord'
  · intro T hv hdim hO hemp
    exact mainFunctor_length_eq_zero hinv P A T hv hdim
      ((MarkedTriple.orderBounded_iff T).mp hO) hemp

theorem isOrderRedSpec_mainFunctor
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : ℕ → Principalization.{u})
    (L L' : Principalization.{u})
    (hlow : IsMaxOrderRedSpec (fun d => d < n) L L')
    (hdiv : ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (A j) L)
    (hstar : StarFacts hinv (fun d => d ≤ n) A)
    (hdes : DescentFacts hinv (fun d => d ≤ n) A L) :
    IsOrderRedSpec (fun d => d ≤ n) (mainFunctor hinv A) L :=
  isOrderRedSpec_of_facts hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) hlow hdiv hstar hdes

end MaxContactFunctor

end Hironaka
