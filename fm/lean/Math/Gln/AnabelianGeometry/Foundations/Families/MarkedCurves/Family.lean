import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.AllGenera
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.OrbitRepresentatives
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedMarking

noncomputable section

namespace PadicSections
namespace G
namespace OrbitCurveFamily

open B HR FrobeniusDatumAction GaloisActionValuationRings OrbitRepresentativeChoice TwistedConstantsFunctionField
open EqualIntermediateFieldCast (tc fieldCast_algebraMap)
open EqualFieldGaloisCast (dc)
open Classical

variable {p l n g : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* HE.GK K} {c : Fin n → π.ker} {S₀ : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))}

def trF (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (r : PL) :
    ∀ h : HE.GK K, HE.act h r.1 = r.1 → (dat hy r).L ≃+* (dat hy r).L :=
  (hL p l n g ka K E π c S₀ PL hy r.1 r.2 (dat hy r)).choose

theorem isDecompositionActionOnCurve_chosenAction (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (r : PL) :
    IsDecompositionActionOnCurve (dat hy r) (trF hL hy r) :=
  (hL p l n g ka K E π c S₀ PL hy r.1 r.2 (dat hy r)).choose_spec

def trT (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (r : PL) (h : HE.GK K) : (dat hy r).L ≃+* (dat hy r).L :=
  if hh : HE.act h r.1 = r.1 then trF hL hy r h hh else RingEquiv.refl _

theorem extendedAction_eq_of_act_eq (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (r : PL) (h : HE.GK K)
    (hh : HE.act h r.1 = r.1) : trT hL hy r h = trF hL hy r h hh := dif_pos hh

abbrev sg (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) : kF (K := K) p ≃+* kF (K := K) p :=
  kAct p (gs hy s)⁻¹

abbrev DD (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) : Dat p l n g π c (rep hy s).1 :=
  dat hy (rep hy s)

theorem hT (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (s : ValuationSubring (HE.Cl K)) :
    @twT (kF (K := K) p) (DD hy s).L (DD hy s).A _ _ (twA (sg hy s)) _ _ l
        (Set.range fun i => twistedConstantsPlace (sg hy s) ((DD hy s).S i)) =
      twT (kF (K := K) p) (DD hy s).L (DD hy s).A l (Set.range (DD hy s).S) := by
  rw [range_tw]; exact tower_twistedConstants_eq _ _ _

def fam (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) : CurveFamilyAnyGenus p l n K π where
  g := g
  L s := (DD hy s).L
  A s := (DD hy s).A
  fL s := (DD hy s).fL
  fA s := (DD hy s).fA
  aL s := twA (sg hy s)
  aA s := (DD hy s).aA
  S s i := twistedConstantsPlace (sg hy s) ((DD hy s).S i)
  al s := (dc (hT hy s)).trans ((DD hy s).al.trans (continuousConjKernel π (es hy s)))
  tr g₁ s s' h := (trT hL hy (rep hy s) ((gs hy s')⁻¹ * g₁ * gs hy s)).trans (curveCastEquiv hy (rep_eq hy h))

end OrbitCurveFamily
end G
end PadicSections
