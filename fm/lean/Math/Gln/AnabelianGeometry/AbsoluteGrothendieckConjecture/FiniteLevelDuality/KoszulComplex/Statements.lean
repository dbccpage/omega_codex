import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Defs

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def KoszulDifferentialRaisesDegree : Prop :=
  ∀ (t k n : ℕ) (f : KoszulMultiComplex p t k), IsInKoszulDegree p t k n f → IsInKoszulDegree p t k (n + 1) (KoszulDifferential₂ p t k f)

def KExact_Cut : Prop :=
  ∀ (t k n : ℕ) (f : KoszulMultiComplex p t k), IsInKoszulDegree p t k (n + 1) f → KoszulDifferential₂ p t k f = 0 →
    ∃ h, IsInKoszulDegree p t k n h ∧ KoszulDifferential₂ p t k h = f

def KoszulKernelDegreeZero : Prop :=
  ∀ (t k : ℕ) (r : KoszulGroupRing p t k), (∀ i, KoszulGenerator p t k i * r = 0) → ∃ c : 𝓞_ℂ_[p], r = c • ∏ i, KoszulNormElement p t k i

def IsKoszulSubsetFamily (t k σ : ℕ) (x : Finset (Fin t) → KoszulGroupRing p t k) : Prop :=
  x ∅ = (p : KoszulGroupRing p t k) ^ (k * σ) ∧
    (∀ (A : Finset (Fin t)) (i : Fin t), A.card ≤ σ → i ∉ A →
      KoszulGenerator p t k i * x (insert i A) = KoszulGenerator p t k i * x A) ∧
    ∀ (A : Finset (Fin t)) (i : Fin t), A.card ≤ σ → i ∈ A → KoszulNormElement p t k i * x A = 0

def KoszulDescent : Prop :=
  ∀ (t k σ : ℕ) (Φ : Finset (Fin t) → Finset (Fin t) → KoszulGroupRing p t k), σ < t →
    (∀ A B, B.card ≠ A.card → Φ A B = 0) →
    (∀ A : Finset (Fin t), A.card < σ →
      KdK p t k (Φ A) = fun B => ∑ i ∈ Finset.univ \ A,
        (koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i * Φ (insert i A) B) →
    (∀ A : Finset (Fin t), A.card = σ → KdK p t k (Φ A) = 0) →
      (p : 𝓞_ℂ_[p]) ^ (k * t) ∣ (p : 𝓞_ℂ_[p]) ^ (k * σ) * KoszulAugmentation p t k (Φ ∅ ∅)

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
