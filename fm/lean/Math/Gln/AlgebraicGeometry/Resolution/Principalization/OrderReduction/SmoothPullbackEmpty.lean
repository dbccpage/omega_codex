import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomProofs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.PullbackDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace MaxContactFunctor

theorem isPullbackSeq_of_coSupport_comap_eq_empty
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
    (T : MarkedTriple.{u}) (h : Hyp P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSeq Y) (hn : n.length = 0)
    (hempty : coSupport (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    IsPullbackSeq φ n (mainFunctor hinv A T).toBlowupSeq := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.structMap := h.valid.smooth
  refine isPullbackSeq_of_length_zero_of_centers_invisible φ n
    (mainFunctor hinv A T).toBlowupSeq hn ?_
  intro i hi ψ hψ
  refine comap_eq_top_of_notMem_support ψ ((mainFunctor hinv A T).toBlowupSeq.center i) ?_
  intro y hy
  have hmem : ((mainFunctor hinv A T).toBlowupSeq.structMap i).base (ψ.base y)
      ∈ coSupport T.ideal T.mult :=
    CorrectnessProofs.center_mem_coSupport T h.valid (mainFunctor hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ coSupport T.ideal T.mult := by
    have h1 : φ.base y
        = ((mainFunctor hinv A T).toBlowupSeq.structMap i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := coSupport_comap T.base T.structMap φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem isPullbackSeq_of_coSupport_comap_eq_empty_of_facts
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
    (B : Principalization.{u})
    (_hstar : StarFacts hinv P A) (_hdesc : DescentFacts hinv P A B)
    (T : MarkedTriple.{u}) (h : Hyp P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSeq Y) (hn : n.length = 0)
    (hempty : coSupport (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    IsPullbackSeq φ n (mainFunctor hinv A T).toBlowupSeq :=
  isPullbackSeq_of_coSupport_comap_eq_empty hinv P A T h Y φ n hn hempty

end MaxContactFunctor

end Hironaka
