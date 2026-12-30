import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum

noncomputable section

namespace PadicSections
namespace G
namespace LA

open HR B GenusOneLevelSubgroup

section IsCuspLayerTriple

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

def IsCuspLayerTriple (S : Fin n → HPlace k L) (i : Fin n) (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) : Prop :=
  Continuous lam ∧ Function.Surjective lam ∧
  (∀ W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W'.1 → twStab W' ≤ lam.ker) ∧
  IsFreeGenusOneAction l (lb0 M) (lb1 M) (lb2 M) T ∧
  (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (x : kernelFixedField₂ lam),
    ((T.tr (lam σ) x : kernelFixedField₂ lam) : twT k L A l (Set.range S)) = σ x) ∧
  twOverSet k L {S i} _ W.1 ∧ IsLayerPlaceUnder lam W T.O

end IsCuspLayerTriple

def CuspLayerIsoExtendsToTower : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l n M : ℕ) [Fact l.Prime]
    (S : Fin n → HPlace k L) (S' : Fin n → HPlace k' L') (i : Fin n)
    (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (lam' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace k L A l (Set.range S)) (W' : towerPlace k' L' A' l (Set.range S'))
    (Tr : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) (Tr' : Tri k' (kernelFixedField₂ lam') (Fin 2 → ZMod M)),
    IsHyperbolicCurveData k L A 1 S → IsHyperbolicCurveData k' L' A' 1 S' → IsCuspLayerTriple S i lam W Tr → IsCuspLayerTriple S' i lam' W' Tr' →
  ∀ (si : k ≃+* k') (th : kernelFixedField₂ lam ≃+* kernelFixedField₂ lam'),
    (∀ a : k, th (algebraMap k _ a) = algebraMap k' _ (si a)) →
    (∀ a x, th (Tr.tr a x) = Tr'.tr a (th x)) →
    (∀ x, x ∈ Tr'.O.1 ↔ th.symm x ∈ Tr.O.1) →
    (∀ (j : Fin n) (V : ValuationSubring (kernelFixedField₂ lam)),
      twOverSet k L {S j} _ V ↔ twOverSet k' L' {S' j} _ (V.comap th.symm.toRingHom)) →
  ∃ Th : twT k L A l (Set.range S) ≃+* twT k' L' A' l (Set.range S'),
    (∀ x : kernelFixedField₂ lam, Th (x : twT k L A l (Set.range S)) = (th x : twT k' L' A' l (Set.range S'))) ∧
    (∀ (j : Fin n) (V : ValuationSubring (twT k L A l (Set.range S))),
      twOverSet k L {S j} _ V ↔ twOverSet k' L' {S' j} _ (V.comap Th.symm.toRingHom)) ∧
    W'.1 = W.1.comap Th.symm.toRingHom ∧
    (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (σ' : towerGaloisGroup₂ k' L' A' l (Set.range S')),
      (∀ x, Th (σ x) = σ' (Th x)) → lam' σ' = lam σ) ∧
    (∀ x : L, ∃ y : L', Th (algebraMap L _ x) = algebraMap L' _ y) ∧
    (∀ y : L', ∃ x : L, Th (algebraMap L _ x) = algebraMap L' _ y) ∧
    ∃ Ad : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ k' L' A' l (Set.range S'),
      (∀ σ x, Th (σ x) = Ad σ (Th x)) ∧ (∀ σ, lam' (Ad σ) = lam σ) ∧
      ∀ (V : towerPlace k L A l (Set.range S)) (V' : towerPlace k' L' A' l (Set.range S')),
        V'.1 = V.1.comap Th.symm.toRingHom → (twStab V).map Ad.toMulEquiv.toMonoidHom = twStab V'

def redL {M N : ℕ} (h : N ∣ M) : Multiplicative (Fin 2 → ZMod M) →* Multiplicative (Fin 2 → ZMod N) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.compLeft (ZMod.castHom h (ZMod N)).toAddMonoidHom (Fin 2))

def TripleLayerLevelLifting : Prop :=
  ∀ (k L₁ A₁ L A : Type) [Field k] [Field L₁] [Algebra k L₁] [Field A₁] [Algebra L₁ A₁]
    [Field L] [Algebra k L] [Field A] [Algebra L A] (p l a b : ℕ) [Fact l.Prime] (hab : a ≤ b),
  p.Prime → CharP k p → l ≠ p → IsAlgClosed k → 3 ≤ l ^ a →
  ∀ (S₁ : Fin 1 → HPlace k L₁) (S : Fin 1 → HPlace k L), IsHyperbolicCurveData k L₁ A₁ 1 S₁ → IsHyperbolicCurveData k L A 1 S →
  ∀ (lam₁ : towerGaloisGroup₂ k L₁ A₁ l (Set.range S₁) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (W₁ : towerPlace k L₁ A₁ l (Set.range S₁)) (T₁ : Tri k (kernelFixedField₂ lam₁) (Fin 2 → ZMod (l ^ b)))
    (T₁N : Tri k (kernelFixedField₂ ((redL (pow_dvd_pow l hab)).comp lam₁)) (Fin 2 → ZMod (l ^ a))),
    IsLayerTriple S₁ lam₁ W₁ W₁ T₁ → IsLayerTriple S₁ ((redL (pow_dvd_pow l hab)).comp lam₁) W₁ W₁ T₁N →
  ∀ (lamN : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ a)))
    (W : towerPlace k L A l (Set.range S)) (TN : Tri k (kernelFixedField₂ lamN) (Fin 2 → ZMod (l ^ a))),
    IsLayerTriple S lamN W W TN → TN.z = T₁N.z →
  ∃ (lamM : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (T' : Tri k (kernelFixedField₂ lamM) (Fin 2 → ZMod (l ^ b))),
    IsLayerTriple S lamM W W T' ∧ T'.z = T₁.z ∧ (redL (pow_dvd_pow l hab)).comp lamM = lamN

end LA
end G
end PadicSections
