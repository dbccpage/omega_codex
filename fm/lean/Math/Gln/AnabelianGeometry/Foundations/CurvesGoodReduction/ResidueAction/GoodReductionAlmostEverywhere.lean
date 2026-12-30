import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Statements

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {L : Type} [Field L] {q : ℕ} [Fact q.Prime]

def NumberFieldEmbeddingValuationRing (j : AlgebraicClosure L →+* PadicAlgCl q) : ValuationSubring L where
  carrier := {a | ‖j (algebraMap L (AlgebraicClosure L) a)‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha
  mem_or_inv_mem' := by
    intro a
    by_cases h : ‖j (algebraMap L (AlgebraicClosure L) a)‖ ≤ 1
    · exact Or.inl h
    · right
      show ‖j (algebraMap L (AlgebraicClosure L) a⁻¹)‖ ≤ 1
      rw [map_inv₀, map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem isValuationRingOf_numberFieldEmbedding (j : AlgebraicClosure L →+* PadicAlgCl q) :
    TowRes_IsOf j (NumberFieldEmbeddingValuationRing j) := fun _ => Iff.rfl

theorem norm_embedding_prime_lt_one (j : AlgebraicClosure L →+* PadicAlgCl q) :
    ‖j (algebraMap L (AlgebraicClosure L) (q : L))‖ < 1 := by
  rw [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)) q]
  rw [show algebraMap ℚ_[q] (PadicAlgCl q) (q : ℚ_[q]) = ((q : ℚ_[q]) : PadicAlgCl q) from rfl,
    PadicAlgCl.norm_extends, Padic.norm_p]
  have : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem norm_embedding_prime_pos (j : AlgebraicClosure L →+* PadicAlgCl q) :
    0 < ‖j (algebraMap L (AlgebraicClosure L) (q : L))‖ := by
  rw [map_natCast, map_natCast, norm_pos_iff]
  exact_mod_cast (Fact.out : q.Prime).ne_zero

theorem inv_prime_not_mem_embeddingValuationRing (j : AlgebraicClosure L →+* PadicAlgCl q) :
    (q : L)⁻¹ ∉ NumberFieldEmbeddingValuationRing j := by
  intro h
  have h1 : ‖j (algebraMap L (AlgebraicClosure L) (q : L)⁻¹)‖ ≤ 1 := h
  rw [map_inv₀, map_inv₀, norm_inv] at h1
  have h2 := (one_lt_inv₀ (norm_embedding_prime_pos j)).mpr (norm_embedding_prime_lt_one j)
  linarith

theorem numberFieldEmbeddingValuationRing_ne_top (j : AlgebraicClosure L →+* PadicAlgCl q) : NumberFieldEmbeddingValuationRing j ≠ ⊤ := by
  intro h
  apply inv_prime_not_mem_embeddingValuationRing j
  rw [h]
  exact ValuationSubring.mem_top _

theorem ringChar_residueField_embeddingValuationRing (j : AlgebraicClosure L →+* PadicAlgCl q) :
    ringChar (IsLocalRing.ResidueField (NumberFieldEmbeddingValuationRing j)) = q := by
  set O := NumberFieldEmbeddingValuationRing j
  have hnu : ¬ IsUnit (q : O) := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv' : (q : L) * (v : L) = 1 := by
      have := congrArg (fun x : O => (x : L)) hv
      simpa using this
    have e : (v : L) = (q : L)⁻¹ := eq_inv_of_mul_eq_one_right hv'
    apply inv_prime_not_mem_embeddingValuationRing j
    rw [← e]
    exact v.2
  have h0 : ((q : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O) q, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal]
    exact hnu
  have hd : ringChar (IsLocalRing.ResidueField O) ∣ q := (ringChar.spec _ q).mp h0
  rcases (Fact.out : q.Prime).eq_one_or_self_of_dvd _ hd with h1 | h1
  · exfalso
    have : ((1 : ℕ) : IsLocalRing.ResidueField O) = 0 := (ringChar.spec _ 1).mpr (by rw [h1])
    simp at this
  · exact h1

end

theorem goodReductionAtAlmostAllPrimes_of_almostAllPlaces (h : Api_AlmostAll2.{0}) : GoodReductionAtAlmostAllPrimes := by
  intro L FL _ _ _ _ hF
  classical
  have hfin := h L FL hF
  refine ⟨hfin.toFinset.image (fun O : ValuationSubring L => ringChar (IsLocalRing.ResidueField O)), ?_⟩
  intro q hq j hqT
  refine ⟨NumberFieldEmbeddingValuationRing j, isValuationRingOf_numberFieldEmbedding j, ?_⟩
  by_contra hbad
  apply hqT
  rw [Finset.mem_image]
  exact ⟨NumberFieldEmbeddingValuationRing j, (Set.Finite.mem_toFinset _).mpr ⟨numberFieldEmbeddingValuationRing_ne_top j, hbad⟩,
    ringChar_residueField_embeddingValuationRing j⟩

end V
end PadicSections
