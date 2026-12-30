import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def EtaleMaxContactEqualization : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    IsMaxContactInvariant k p A μ →
    (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      CoordinatesDef2 p (H₁ :: N) → CoordinatesDef2 p (H₂ :: N) →
      IsAdmissibleHypersurface k p A μ H₁ → IsAdmissibleHypersurface k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        coSupport A μ ⊆ Set.range ψ₁.base ∧
        coSupport A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@maxContactIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@maxContactIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def MaxContactControlledChain : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : MarkedBlowupSeq q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.obj i).IdealSheafData,
        (((u.center i).support : Set ↥(u.obj i)) ⊆ ((J.support : Set ↥(u.obj i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.obj i).IdealSheafData,
        c 0 = (maxContactIdeal k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          exceptionalIdeal (u.blowupMap i) (u.center i) * c (i + 1) =
            (c i).comap (u.blowupMap i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace OrderRed

structure CorrectnessInputs : Prop where
  maxContactChain : MaxContactControlledChain.{u}
  center_mem_coSupport : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (s : T.Seq) (i : ℕ),
    i < s.length → ∀ x : ↥(s.obj i),
      x ∈ (((s.center i).support : Set ↥(s.obj i))) →
      (s.structMap i).base x ∈ coSupport T.ideal T.mult
  dBalanced_comap : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      IsDBalanced T.base T.structMap T.ideal T.mult →
      IsDBalanced T.base q (T.ideal.comap h) T.mult
  schemeDim_le_of_etale : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → schemeDim V ≤ schemeDim P
  isLocallyNoetherian_obj : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (s : T.Seq) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.obj i)
  lifting : LiftCongruence.{u}
  smooth_center_radical : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  etaleEqualization : EtaleMaxContactEqualization.{u}
  isStrictPullbackSeq : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSeq X')
      (s : BlowupSeq X), IsPullbackSeq φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.obj i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.obj i))),
        (s.structMap i).base x ∈ Set.range φ.base) →
      IsStrictPullbackSeq φ s' s
  valid_pullbackAlong : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structMap = q → (T.pullbackAlong Y q h).Valid

end OrderRed

end Hironaka

end
