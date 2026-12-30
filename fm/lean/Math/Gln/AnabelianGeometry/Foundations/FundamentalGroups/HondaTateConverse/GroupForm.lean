import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.ConjugatePlaces

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj

def FrobeniusFiniteOrbits : Prop :=
  ∀ (p q : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → IsAlgClosed k → CharP k p → (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) →
    IsAlgClosure L A → IsFunField k L →
    ∀ ps : sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ ≃+* sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ,
      isSigmaFrobenius q ps → ∀ t, {y | ∃ m : ℕ, (⇑ps)^[m] t = y}.Finite

def TowerConverseGroupForm : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → IsAlgClosed k → CharP k p → (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) →
    IsAlgClosure L A → IsFunField k L → IsGenus k L g → ∀ _ : Fact l.Prime, l ≠ p →
    ∀ ps : sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ ≃+* sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ,
      isSigmaFrobenius q ps →
    ∃ (_ : MulAction (sigmaGaloisGroup k L A {r | r.Prime ∧ r ≠ p} Set.univ)
        (sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ)),
      (∀ (σ : sigmaGaloisGroup k L A {r | r.Prime ∧ r ≠ p} Set.univ) (W : sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ),
        σ • W = sigmaPlaceMap σ W) ∧
      ∃ V : FrobeniusGroupData k (sigmaGaloisGroup k L A {r | r.Prime ∧ r ≠ p} Set.univ)
          (sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ),
        V.p = p ∧ V.q = q ∧
        (∀ σ t, V.ph σ t = ps (σ (ps.symm t))) ∧
        (∀ W, (V.Ph W).1 = W.1.comap ps.symm.toRingHom) ∧
        (∀ (x : sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ) (t : L)
            (r v : sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ) (n : ℕ),
          (x.1.comap (algebraMap L _)).valuation t < 1 →
          (∀ a : L, (x.1.comap (algebraMap L _)).valuation a < 1 →
            (x.1.comap (algebraMap L _)).valuation a ≤ (x.1.comap (algebraMap L _)).valuation t) →
          0 < n → ¬ p ∣ n → x.1.valuation v = 1 → r ^ n = algebraMap L _ t * v →
          x.1.valuation (V.c x r / r - algebraMap L _ (algebraMap k L (V.ze n))) < 1) ∧
        V.EveryLevelHasCoreData (PadicAlgCl l) ∧
        ∀ (j : ℕ) (D : V.LevelCoreData ⊤ j (PadicAlgCl l)), (D.A.g : ℤ) = g

end G
end PadicSections
