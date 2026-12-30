import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.LocalBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
section
open NumberField Matrix
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace BaseChangeAndInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
open AutomorphicRepresentationsGL (Cusp)
def DepthZeroTypeSupercuspidal : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin m)) (P : Ideal Zb) (t : ℕ) (θ : G → ℂˣ),
  m.Prime → Fd K → π.Unitary → IsDepthZeroSupercuspidalType π P t θ → IsSupercuspidalAt₂ π P ∧
    ∀ π' : Cusp K (Fin m), π'.Unitary → (IsDepthZeroSupercuspidalType π' P t θ ↔ IsUnramifiedTwistAt π' π P)
def JacquetLanglandsLevelZero {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal) (t : ℕ) : Prop :=
  ∀ (B : Type) [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B] (C : AdConj K)
    (S : Finset (Pl K)), DefiniteUnitaryGroup.Datum B m C S → ∀ w : Pl K, w = (pt K P hP).v → w ∈ S → ∀ L : DefiniteUnitaryGroup.LocDiv m B w,
    ∃ η : L.κ →* ℂ, (∀ u ≠ 0, η u ^ t = 1) ∧ ∀ π' : Cusp K (Fin m), IsUnramifiedTwistAt π' π P → ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ),
      SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r → SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (π'.loc w) → ∃ y ≠ 0, ∀ (g : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) (x : L.O),
        (g : DefiniteUnitaryGroup.LocalAlgebraAt B w) = x → L.red x ≠ 0 → r g *ᵥ y = η (L.red x) • y
def DepthZeroTypeTwoPlaces : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P P' : Ideal Zb) (hP : P.IsMaximal)
  (t : ℕ) (θ : G → ℂˣ), m.Prime → Rg π → Spl K P → Dec P ≤ Gal K → t.Prime → m + 1 < t → m + 1 < GaloisComparison.qq K P →
  IsDepthZeroSupercuspidalType π P t θ → Spl K P' → IsSupercuspidalAt₂ π P' → ¬ Same (kp K) P P' → JacquetLanglandsLevelZero π P hP t
def B3c : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal)
  (t : ℕ) (θ : G → ℂˣ), m.Prime → m ≠ 2 → Fd K → π.Unitary → Spl K P → Dec P ≤ Gal K → t.Prime → m + 1 < t →
  m + 1 < GaloisComparison.qq K P → IsDepthZeroSupercuspidalType π P t θ → JacquetLanglandsLevelZero π P hP t
end BaseChangeAndInduction
end
end
section
open NumberField Matrix
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace BaseChangeAndInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl)
def cjA {x : WeilDeligneTheory.Pt} (s : ℂ ≃+* ℂ) (a : Cl x) : Cl x := cl (DefiniteUnitaryGroup.cjR s a.out.2)
def GaloisConjUnramifiedTwist {x : WeilDeligneTheory.Pt} (a : Cl x) (m t : ℕ) : Prop :=
  (∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∃ z, cjA s a = tw (nu x z) a) ∧
  ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → cc a u ^ m = 1
def B3l : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P P' : Ideal Zb) (hP : P.IsMaximal)
  (t : ℕ) (θ : G → ℂˣ), m.Prime → Rg π → Spl K P → Dec P ≤ Gal K → t.Prime → m + 1 < t → m + 1 < GaloisComparison.qq K P →
  IsDepthZeroSupercuspidalType π P t θ → Spl K P' → IsSupercuspidalAt₂ π P' → ¬ Same (kp K) P P' → GaloisConjUnramifiedTwist (clP π P hP) m t
end BaseChangeAndInduction
end
end
