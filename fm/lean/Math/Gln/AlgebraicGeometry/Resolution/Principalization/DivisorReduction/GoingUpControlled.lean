import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace BlowupData

private theorem pow_ctrlIdeal_le_pow_ctrlIdeal_of_dvd {X : Scheme.{u}} (d : BlowupData X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (hdivA : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B = (d.ctrlIdeal A m i).comap (d.map i))
    (hdivK : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ (m - l) * B =
        (d.ctrlIdeal K (m - l) i).comap (d.map i)) :
    d.ctrlIdeal K (m - l) t ^ m ≤ d.ctrlIdeal A m t ^ (m - l) := by
  revert ht hdivA hdivK
  induction t with
  | zero =>
      intro _ _ _
      rw [BlowupData.ctrlIdeal_zero, BlowupData.ctrlIdeal_zero,
        ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht hdivA hdivK
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have hcart : IsEffectiveCartier (exceptionalIdeal (d.map n) (d.center n)) :=
        isEffectiveCartier_exceptionalIdeal (d.isBlowup n hn)
      exact pow_ctrlIdeal_le_pow_ctrlIdeal_succ d K A m l n hcart
        (hdivK n (Nat.lt_succ_self n)) (hdivA n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => hdivA i (Nat.lt_succ_of_lt hi))
          (fun i hi => hdivK i (Nat.lt_succ_of_lt hi)))

theorem exists_pow_mul_eq_comap_ctrlIdeal {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : BlowupData X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : CoordinatesDef1 (d.proj t ≫ p) (d.center t) E)
    (hord : ↑(d.center t).support ⊆ coSupport (d.ctrlIdeal A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      exceptionalIdeal (d.map t) (d.center t) ^ n * B = (d.ctrlIdeal A n t).comap (d.map t) := by
  have hle : d.ctrlIdeal A n t ≤ d.center t ^ n :=
    derivations_lemma2 (d.proj t ≫ p) (d.center t) (d.ctrlIdeal A n t) E hE n hord
  obtain ⟨B, hB, -⟩ :=
    existsUnique_mul_pow_eq_comap_of_isBlowup (d.map t) (d.center t) (d.ctrlIdeal A n t) n
      (d.isBlowup t ht) hle
  exact ⟨B, hB⟩

end BlowupData

namespace DivisorRedStep

theorem pow_pushedDerivIdeal_le_pow_ctrlIdeal
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (hdivA : ∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i))
    (hdivD : ∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i)) :
    pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (pushed hres hno T j hj I₀ E₀ s hpr).length := by
    rw [pushed_length hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact BlowupData.pow_ctrlIdeal_le_pow_ctrlIdeal_of_dvd (pushed hres hno T j hj I₀ E₀ s hpr)
    (derivIdealSheafIter T.base T.structMap l I₀) I₀ T.mult l
    (IsDBalanced.pow_le T.base T.structMap hbal hl) t ht' hdivA hdivD

end DivisorRedStep

end Hironaka

end
