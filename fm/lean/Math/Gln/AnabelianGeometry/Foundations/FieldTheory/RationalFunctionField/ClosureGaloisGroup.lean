import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

abbrev RatFuncZModClosure : Type := Cl (RatFunc (ZMod p))

abbrev RatFuncZModGaloisGroup : Type := GK (RatFunc (ZMod p))

def cX : RatFuncZModClosure p := algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) RatFunc.X

def IsConstantFieldEmbedding (e1 : D.Om → RatFuncZModClosure p) : Prop :=
  Set.InjOn e1 (algebraicConstants p D) ∧ Set.MapsTo e1 (algebraicConstants p D) (kSet (K := RatFunc (ZMod p)) p) ∧ e1 1 = 1 ∧
  ∀ x ∈ algebraicConstants p D, ∀ y ∈ algebraicConstants p D, e1 (x + y) = e1 x + e1 y ∧ e1 (x * y) = e1 x * e1 y

def ConstantsFixingSubgroup₂ (e1 : D.Om → RatFuncZModClosure p) (k0 : Set D.Om) : Subgroup (RatFuncZModGaloisGroup p) :=
  (IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' k0)).fixingSubgroup

def LevelConstants (m b : ℕ) : Set D.Om := {c | c ∈ LevelCompositumField l D m b ∧ c ∈ algebraicConstants p D}

def CkP : Set D.Om := {c | c ^ p = c}

def LevelConstantsFixingSubgroup (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) : Subgroup (RatFuncZModGaloisGroup p) := ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m b)

def CPartner (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (k0 : Set D.Om) (g : GK K)
    (u : ValuationSubring (Cl K)) (n : ℕ) (x : RatFuncZModGaloisGroup p) : Prop :=
  Fr p g u n ∧ ∃ i, t ∈ D.R i ∧ (∀ z ∈ k0, z ∈ D.R i) ∧
    ∃ W : ValuationSubring (RatFuncZModClosure p), Fr p x W n ∧
    ∃ c ∈ kSet (K := RatFunc (ZMod p)) p, W.valuation (cX p - c) < 1 ∧
    ∃ j : RatFuncZModClosure p → Cl K, Set.BijOn j (kSet (K := RatFunc (ZMod p)) p) (kSet (K := K) p) ∧
      (∀ x ∈ kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ kSet (K := RatFunc (ZMod p)) p,
        j (x + y) = j x + j y ∧ j (x * y) = j x * j y) ∧
      (∀ z ∈ k0, j (e1 z) = D.ev i u z) ∧ j c = D.ev i u t

def PartnerPairLimitSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om) :
    Set (GK K × RatFuncZModGaloisGroup p) :=
  ⋂ (S : Set (ValuationSubring K)) (_ : S.Finite), closure
    {q | q.1 ∈ H ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 k0 ∧ ∃ u ∈ D.PL, below u ∉ S ∧
      ∃ n, CPartner p D e1 t k0 q.1 u n q.2}

def PartnerPairLimitSetOfLevel (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m b : ℕ) : Set (GK K × RatFuncZModGaloisGroup p) :=
  PartnerPairLimitSet p D e1 t (GLa l D m b) (LevelConstants p l D m b)

def PartnerPairLimitSetLevelZero (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (m : ℕ) : Set (GK K × RatFuncZModGaloisGroup p) :=
  PartnerPairLimitSet p D e1 t (D.Km m).fixingSubgroup (CkP p D)

def cMapE1 (e1 : D.Om → RatFuncZModClosure p) (P : Polynomial D.Om) : Polynomial (RatFuncZModClosure p) :=
  ∑ n ∈ P.support, Polynomial.monomial n (e1 (P.coeff n))

def CDegIs {E : Type} [Field E] (g : GK E) (a : ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, ∀ c ∈ kSet (K := E) p, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ (a.1 n).val)

end HE
end G
end PadicSections

end
