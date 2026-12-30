import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

namespace PadicSections
namespace G

theorem isClosed_fixing_roots_pow_eq_self (q : ℕ) {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (m : ℕ) :
    IsClosed {g : L ≃ₐ[K] L | ∀ y : L, y ^ (q ^ m) = y → g y = y} := by
  have : {g : L ≃ₐ[K] L | ∀ y : L, y ^ (q ^ m) = y → g y = y} =
      ⋂ y ∈ {y : L | y ^ (q ^ m) = y}, {g : L ≃ₐ[K] L | g y = y} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  rw [this]
  exact isClosed_biInter fun y _ => isClosed_setOf_algEquiv_apply_eq₂ y _

theorem exists_fixing_constants_subset_of_isOpen (q : ℕ) {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [CompactSpace (L ≃ₐ[K] L)]
    (U : Subgroup (L ≃ₐ[K] L)) (hU : IsOpen (U : Set (L ≃ₐ[K] L)))
    (hD : ∀ g : L ≃ₐ[K] L, (∀ y : L, (∃ n : ℕ, 1 ≤ n ∧ y ^ (q ^ n) = y) → g y = y) → g ∈ U) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g : L ≃ₐ[K] L, (∀ y : L, y ^ (q ^ m) = y → g y = y) → g ∈ U := by
  classical
  let t : ℕ → Set (L ≃ₐ[K] L) := fun i =>
    {g : L ≃ₐ[K] L | ∀ y : L, y ^ (q ^ (i + 1).factorial) = y → g y = y} \
      (U : Set (L ≃ₐ[K] L))
  by_contra hne
  push_neg at hne
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨g, hg1, hg2⟩ := hne (i + 1).factorial (Nat.factorial_pos _)
    exact ⟨g, hg1, hg2⟩
  have htcl : ∀ i, IsClosed (t i) := fun i =>
    (isClosed_fixing_roots_pow_eq_self q _).sdiff hU
  have htd : ∀ i, t (i + 1) ⊆ t i := by
    intro i g ⟨hg1, hg2⟩
    refine ⟨fun y hy => hg1 y ?_, hg2⟩
    obtain ⟨b, hb⟩ : (i + 1).factorial ∣ (i + 1 + 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    rw [hb]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ _ y hy b
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  have hgD : ∀ y : L, (∃ n : ℕ, 1 ≤ n ∧ y ^ (q ^ n) = y) → g y = y := by
    intro y ⟨n, hn, hyn⟩
    have hgi := (Set.mem_iInter.mp hg (n - 1)).1
    apply hgi
    obtain ⟨b, hb⟩ : n ∣ (n - 1 + 1).factorial := by
      rw [Nat.sub_add_cancel hn]
      exact Nat.dvd_factorial (by omega) le_rfl
    rw [hb]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ _ y hyn b
  exact (Set.mem_iInter.mp hg 0).2 (hD g hgD)

end G
end PadicSections
