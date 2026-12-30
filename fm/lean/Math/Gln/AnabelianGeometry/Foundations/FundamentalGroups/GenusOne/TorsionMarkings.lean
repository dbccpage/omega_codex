import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

section Lab

variable {F : Type} [Group F] [TopologicalSpace F] (l : ℕ) [Fact l.Prime]

def laM (la : F →* Multiplicative (Fin 2 → ℤ_[l])) (b : ℕ) : F →* Multiplicative (Fin 2 → ZMod (l ^ b)) :=
  (AddMonoidHom.toMultiplicative
    (AddMonoidHom.compLeft (PadicInt.toZModPow (p := l) b).toAddMonoidHom (Fin 2))).comp la

def IsAdicLabelling {n : ℕ} (c : Fin n → F) (la : F →* Multiplicative (Fin 2 → ℤ_[l])) : Prop :=
  Continuous la ∧ Function.Surjective la ∧ (∀ i, la (c i) = 1) ∧
    ∀ b : ℕ, (laM l la b).ker = LevelSubgroup₆ c (l ^ b)

end Lab

def lb0 (M : ℕ) : Fin 2 → ZMod M := ![1, 0]
def lb1 (M : ℕ) : Fin 2 → ZMod M := ![0, 1]
def lb2 (M : ℕ) : Fin 2 → ZMod M := ![1, 1]

section Lay

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

abbrev kernelFixedField₂ {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) : Type :=
  IntermediateField.fixedField lam.ker

instance lyY_alg {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) :
    Algebra k (kernelFixedField₂ lam) :=
  ((algebraMap L (kernelFixedField₂ lam)).comp (algebraMap k L)).toAlgebra

def IsLayerPlaceUnder {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace k L A l S) (V : HPlace k (kernelFixedField₂ lam)) : Prop :=
  V.1 = W.1.comap (IntermediateField.val (IntermediateField.fixedField lam.ker)).toRingHom

def IsLayerTriple (S : Fin n → HPlace k L) (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W Ws : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) : Prop :=
  Continuous lam ∧ Function.Surjective lam ∧
  (∀ W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W'.1 → twStab W' ≤ lam.ker) ∧
  IsFreeGenusOneAction l (lb0 M) (lb1 M) (lb2 M) T ∧
  (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (x : kernelFixedField₂ lam),
    ((T.tr (lam σ) x : kernelFixedField₂ lam) : twT k L A l (Set.range S)) = σ x) ∧
  (∃ h : 0 < n, twOverSet k L {S ⟨0, h⟩} _ W.1) ∧ IsLayerPlaceUnder lam W T.O ∧
  (n = 2 → (∃ h : 1 < n, twOverSet k L {S ⟨1, h⟩} _ Ws.1) ∧ IsLayerPlaceUnder lam Ws T.Q) ∧
  (n = 1 → l ≠ 2 → T.Q = T.O) ∧
  (n = 1 → l = 2 → CarriesPlace₂ (T.tr (Multiplicative.ofAdd (lb0 M))) T.O T.Q)

def HasTameValue {S : Set (HPlace k L)} (W : towerPlace k L A l S) (ga : towerGaloisGroup₂ k L A l S) (ze : ℕ → k) : Prop :=
  twRoots k l ze ∧ twCan ze W ga

end Lay

end GenusOneLevelSubgroup
end G
end PadicSections
