import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.CocycleValue
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusQuotient

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusValueDerivation

open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem algebraicConstants_pow_mem {z : D.Om} (hz : z ∈ algebraicConstants p D) (k : ℕ) : z ^ k ∈ algebraicConstants p D := by
  obtain ⟨N, hN, h⟩ := hz
  exact ⟨N, hN, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem constantsMap_pow (io : D.Om → Cl K) (hI : IsEquivariantConstantEmbedding p D io) {z : D.Om} (hz : z ∈ algebraicConstants p D) :
    ∀ k, io (z ^ k) = io z ^ k
  | 0 => by simpa using hI.2.2.1
  | k + 1 => by
    rw [pow_succ, (hI.2.2.2.1 _ (algebraicConstants_pow_mem p D hz k) _ hz).2, constantsMap_pow io hI hz k, pow_succ]

theorem e1_pow (e1 : D.Om → RatFuncZModClosure p) (hI : IsConstantFieldEmbedding p D e1) {z : D.Om} (hz : z ∈ algebraicConstants p D) :
    ∀ k, e1 (z ^ k) = e1 z ^ k
  | 0 => by simpa using hI.2.2.1
  | k + 1 => by
    rw [pow_succ, (hI.2.2.2 _ (algebraicConstants_pow_mem p D hz k) _ hz).2, e1_pow e1 hI hz k, pow_succ]

theorem coeff_level (hO : OmAx l D) (m' : ℕ) (P Q : Polynomial D.Om) :
    ∃ m'', m' ≤ m'' ∧ ∀ n, P.coeff n ∈ D.Omm m'' ∧ Q.coeff n ∈ D.Omm m'' := by
  classical
  let fn : D.Om → ℕ := fun x => Classical.choose (hO.2.2.1 x)
  have hfn : ∀ x, x ∈ D.Omm (fn x) := fun x => Classical.choose_spec (hO.2.2.1 x)
  let S := P.support ∪ Q.support
  refine ⟨max m' (S.sup fun n => max (fn (P.coeff n)) (fn (Q.coeff n))), le_max_left _ _, ?_⟩
  intro n
  by_cases hn : n ∈ S
  · have hle : max (fn (P.coeff n)) (fn (Q.coeff n)) ≤
        max m' (S.sup fun n => max (fn (P.coeff n)) (fn (Q.coeff n))) :=
      le_trans (Finset.le_sup (f := fun n => max (fn (P.coeff n)) (fn (Q.coeff n))) hn)
        (le_max_right _ _)
    exact ⟨hO.2.1 (le_trans (le_max_left _ _) hle) (hfn _),
      hO.2.1 (le_trans (le_max_right _ _) hle) (hfn _)⟩
  · have hP : P.coeff n = 0 := by
      by_contra h; exact hn (Finset.mem_union_left _ (Polynomial.mem_support_iff.2 h))
    have hQ : Q.coeff n = 0 := by
      by_contra h; exact hn (Finset.mem_union_right _ (Polynomial.mem_support_iff.2 h))
    rw [hP, hQ]; exact ⟨zero_mem _, zero_mem _⟩

end FrobeniusValueDerivation
end G
end PadicSections

end
