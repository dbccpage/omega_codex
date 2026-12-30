import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.ExtensionToTower
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Contact

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {L : Type} [Field L] {q : ℕ} [Fact q.Prime]

def AlgClosureEmbeddingValuationRing (j : AlgebraicClosure L →+* PadicAlgCl q) : ValuationSubring (AlgebraicClosure L) where
  carrier := {c | ‖j c‖ ≤ 1}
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
    by_cases h : ‖j a‖ ≤ 1
    · exact Or.inl h
    · right
      show ‖j a⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem mem_algClosureEmbeddingValuationRing_iff (j : AlgebraicClosure L →+* PadicAlgCl q) (c : AlgebraicClosure L) :
    c ∈ AlgClosureEmbeddingValuationRing j ↔ ‖j c‖ ≤ 1 := Iff.rfl

theorem norm_decomposition_pow_apply_le_one {j : AlgebraicClosure L →+* PadicAlgCl q} {g : AbsGaloisGroup L}
    (hg : g ∈ PlaceDecompositionGroup₃ j) (k : ℕ) (c : AlgebraicClosure L) (hc : ‖j c‖ ≤ 1) :
    ‖j ((g ^ k) c)‖ ≤ 1 := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact hg _ ih

theorem exists_pow_apply_eq_self₄ (g : AbsGaloisGroup L) (c : AlgebraicClosure L) :
    ∃ n : ℕ, 0 < n ∧ (g ^ n) c = c := by
  have hi : IsIntegral L c := Algebra.IsIntegral.isIntegral c
  have h0 : minpoly L c ≠ 0 := minpoly.ne_zero hi
  have hmem : ∀ k : ℕ, (g ^ k) c ∈ (minpoly L c).rootSet (AlgebraicClosure L) := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨h0, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  obtain ⟨a, b, hab, he⟩ := (Polynomial.rootSet_finite (minpoly L c) (AlgebraicClosure L)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (g ^ k) c) hmem
  refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
  apply (g ^ a).injective
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
  exact he.symm

theorem norm_decomposition_apply_le_one_iff {j : AlgebraicClosure L →+* PadicAlgCl q} {g : AbsGaloisGroup L}
    (hg : g ∈ PlaceDecompositionGroup₃ j) (c : AlgebraicClosure L) : ‖j (g c)‖ ≤ 1 ↔ ‖j c‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => hg c h⟩
  obtain ⟨n, hn, he⟩ := exists_pow_apply_eq_self₄ g c
  have := norm_decomposition_pow_apply_le_one hg (n - 1) (g c) h
  rw [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, he] at this
  exact this

end

end V
end PadicSections

end
