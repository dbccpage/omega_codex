import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Transport

noncomputable section

namespace PadicSections
namespace G
namespace PrimeConstantsFixed

open HE ConstantsValuationRigidity PartnerTransport

variable {p : ℕ} [hp : Fact p.Prime]

instance charA1 : CharP (RatFuncZModClosure p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFuncZModClosure p)).injective p

theorem primeField_subset_levelConstants {K : Type} [Field K] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0) (m b : ℕ) :
    CkP p D ⊆ LevelConstants p l D m b := by
  intro z hz
  have : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hc)
  have hz' : z ^ p = z := hz
  refine ⟨?_, ⟨1, le_rfl, by simpa using hz'⟩⟩
  have : z ∈ (⊥ : Subfield D.Om) := (Subfield.mem_bot_iff_pow_eq_self D.Om p).mpr hz'
  exact (bot_le : (⊥ : Subfield D.Om) ≤ LevelCompositumField l D m b) this

theorem constantsEmbedding_primeField_mem_bot {K : Type} [Field K] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1)
    (z : D.Om) (hz : z ∈ CkP p D) : e1 z ∈ (⊥ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) := by
  have hz' : z ^ p = z := hz
  have hk : ∀ k : ℕ, z ^ k ∈ algebraicConstants p D := by
    intro k; refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, ← pow_mul, Nat.mul_comm, pow_mul, hz']
  have hpow : ∀ k : ℕ, e1 (z ^ k) = e1 z ^ k := by
    intro k
    induction k with
    | zero => simpa using he.2.2.1
    | succ k ih =>
      rw [pow_succ, (he.2.2.2 _ (hk k) _ (by simpa using hk 1)).2, ih, pow_succ]
  have h1 : e1 z ^ p = e1 z := by rw [← hpow, hz']
  have : e1 z ∈ (⊥ : Subfield (RatFuncZModClosure p)) := (Subfield.mem_bot_iff_pow_eq_self (RatFuncZModClosure p) p).mpr h1
  exact (bot_le : (⊥ : Subfield (RatFuncZModClosure p)) ≤
    (⊥ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)).toSubfield) this

theorem mem_fixingGroup_primeField {K : Type} [Field K] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1)
    (σ : RatFuncZModGaloisGroup p) : σ ∈ ConstantsFixingSubgroup₂ p D e1 (CkP p D) := by
  unfold ConstantsFixingSubgroup₂
  have : IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' CkP p D) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact constantsEmbedding_primeField_mem_bot D e1 he z hz
  rw [this, IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top σ

theorem apply_constantsEmbedding_primeField {K : Type} [Field K] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1)
    (σ : RatFuncZModGaloisGroup p) (z : D.Om) (hz : z ∈ CkP p D) : σ (e1 z) = e1 z := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (constantsEmbedding_primeField_mem_bot D e1 he z hz)
  rw [← hr]; exact σ.commutes r

end PrimeConstantsFixed
end G
end PadicSections

end
