import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.TwistedFixedStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

noncomputable section

namespace PadicSections
namespace G

open HE

def FrobeniusModelForPicardAction : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → σ.σ z = z) →
      ∀ b : ℤ_[r], (∀ (c : ℕ) (z : L), z ^ (r ^ c) = 1 → σ.σ z = z ^ (PadicInt.appr b c)) →
        ∃ (q M : ℕ) (s : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L), 1 ≤ M ∧ (∃ d : ℕ, 1 ≤ d ∧ q = p ^ d) ∧
          (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ L c) = algebraMap _ L c ^ q) ∧
          (∀ x : L, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) ∧
          ∀ c : ℕ, ∃ n : ℕ, (∀ D : B.PicardZero (ClosureConstantField (K := K) p) L, (r ^ c) • D = 0 →
              (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ)^[M] D =
                B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (PadicSections.O.ConstantPreservingAutPowers.pow s n) D) ∧
            (PadicInt.toZModPow c b) ^ M = ((q : ℕ) : ZMod (r ^ c)) ^ n

def FrobeniusPowerPicardFixedCount : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], p.Prime → CharP k p →
    IsAlgClosed k → B.IsFunField k F →
    (∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → Finite (B.Pic0Tors k F N)) →
    ∀ (q : ℕ) (s : B.ConstantPreservingAut₃ k F), (∃ d : ℕ, 1 ≤ d ∧ q = p ^ d) →
      (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ (τ : B.PicardZero k F → B.PicardZero k F) (b : ℤ_[r]),
      (∀ n : ℕ, 1 ≤ n → b ^ n ≠ 1) →
      (∀ c : ℕ, ∃ n : ℕ, (∀ D : B.PicardZero k F, (r ^ c) • D = 0 →
          τ D = B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (PadicSections.O.ConstantPreservingAutPowers.pow s n) D) ∧
        PadicInt.toZModPow c b = ((q : ℕ) : ZMod (r ^ c)) ^ n) →
      ∃ C : ℕ, ∀ c : ℕ, Nat.card {D : B.PicardZero k F // (r ^ c) • D = 0 ∧ τ D = D} ≤ C

end G
end PadicSections

end
