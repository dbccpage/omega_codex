import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
namespace ResidualTraceField
open PolarisedDeformation DworkFamily DworkFamily.F

lemma pow_unit {p : ℕ} [Fact p.Prime] (t : kl p) : ∃ k : ℕ, 0 < k ∧ t ^ (p ^ k) = t := by
  have pp : p.Prime := Fact.out
  by_cases h : t = 0
  · exact ⟨1, one_pos, by simp [h, pp.pos.ne']⟩
  obtain ⟨m, cop, hm⟩ := GaloisComparison.fin_order_kl (Units.mk0 t h)
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact absurd (by simpa using cop) pp.ne_one
    · exact h0
  have hm' : t ^ m = 1 := by simpa using congrArg Units.val hm
  refine ⟨m.totient, Nat.totient_pos.2 m0, ?_⟩
  have e : p ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient cop.symm
  have : t ^ (p ^ m.totient) = t ^ 1 := by
    rw [← Nat.div_add_mod (p ^ m.totient) m, pow_add, pow_mul, hm', one_pow, one_mul]
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have : p ^ m.totient % m = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt h1] using e
      rw [this]
    · have : m = 1 := by omega
      subst this
      have t1 : t = 1 := by simpa using hm'
      simp [t1]
  simpa using this

lemma pow_iter {p : ℕ} [Fact p.Prime] {t : kl p} {k : ℕ} (h : t ^ (p ^ k) = t) (j : ℕ) : t ^ (p ^ (k * j)) = t := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

lemma fin_pow {p : ℕ} [Fact p.Prime] {S : Set (kl p)} (hS : S.Finite) :
    ∃ a : ℕ, 0 < a ∧ ∀ t ∈ S, t ^ (p ^ a) = t := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨a, a0, ha⟩ := ih
    obtain ⟨k, k0, hk⟩ := pow_unit (p := p) x
    refine ⟨a * k, Nat.mul_pos a0 k0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · rw [Nat.mul_comm]; exact pow_iter hk a
    · exact pow_iter (ha t ht) k

end ResidualTraceField

theorem fina : ResidualTraceFiniteField := by
  intro n p _ F r fF rep
  have hom := DworkFamily.F.QuadraticStepLemmas.hom_red rep
  have fi := DworkFamily.CharacterTwistImage.fin_img fF hom (PolarisedDeformation.th2.sm_red_of_isRep rep)
  obtain ⟨a, a0, ha⟩ := ResidualTraceField.fin_pow (fi.image fun x => x.val.trace)
  exact ⟨a, a0, fun g hg => ha _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩⟩

end DworkFamily.Q
