import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusFiniteLevel

open scoped Pointwise

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₅ {L : Type} [Field L] (q a : ℕ) (y : L) (hy : y ^ (q ^ a) = y) :
    ∀ b : ℕ, y ^ (q ^ (a * b)) = y := by
  intro b
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]

theorem isClosed_setOf_algEquiv_apply_eq₂ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (y c : L) : IsClosed {g : L ≃ₐ[K] L | g y = c} := by
  by_cases h : ∃ g0 : L ≃ₐ[K] L, g0 y = c
  · obtain ⟨g0, hg0⟩ := h
    have hst : IsClosed (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) :=
      Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral y)
    have heq : {g : L ≃ₐ[K] L | g y = c} =
        g0 • (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) := by
      ext g
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff, smul_eq_mul, AlgEquiv.smul_def, AlgEquiv.mul_apply]
      constructor
      · intro hg
        rw [hg, ← hg0]
        exact g0.symm_apply_apply y
      · intro hg
        have := congrArg g0 hg
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
        rw [this, hg0]
    rw [heq]
    exact hst.leftCoset g0
  · push Not at h
    convert isClosed_empty
    ext g
    simp [h g]

theorem exists_algEquiv_frobenius_on_constants {ka K L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field L] [Algebra K L] [IsGalois K L]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) :
    ∃ g : L ≃ₐ[K] L, ∀ y : L, (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) →
      g y = y ^ Nat.card ka := by
  classical
  let t : ℕ → Set (L ≃ₐ[K] L) := fun i =>
    {g | ∀ y : L, y ^ (Nat.card ka ^ (i + 1).factorial) = y → g y = y ^ Nat.card ka}
  have htcl : ∀ i, IsClosed (t i) := by
    intro i
    have : t i = ⋂ y ∈ {y : L | y ^ (Nat.card ka ^ (i + 1).factorial) = y},
        {g : L ≃ₐ[K] L | g y = y ^ Nat.card ka} := by
      ext g
      simp [t]
    rw [this]
    exact isClosed_biInter fun y _ => isClosed_setOf_algEquiv_apply_eq₂ y _
  have htd : ∀ i, t (i + 1) ⊆ t i := by
    intro i g hg y hy
    apply hg
    have hd : (i + 1).factorial ∣ (i + 1 + 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    obtain ⟨b, hb⟩ := hd
    rw [hb]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ _ y hy b
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_finite_level (L := L) hK (i + 1).factorial (Nat.factorial_pos _)
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  refine ⟨g, fun y ⟨n, hn, hy⟩ => ?_⟩
  have hgi := Set.mem_iInter.mp hg (n - 1)
  apply hgi
  have hd : n ∣ (n - 1 + 1).factorial := by
    rw [Nat.sub_add_cancel hn]
    exact Nat.dvd_factorial (by omega) le_rfl
  obtain ⟨b, hb⟩ := hd
  rw [hb]
  exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ _ y hy b

theorem ksCycFrob : TowerFrobeniusLiftExists := by
  intro l ka K _ _ _ _ hG hF
  obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_on_constants (L := M ka K l) hF.2.2
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨n, hn, hxn⟩ := hx
  rw [pow_one]
  apply hg
  refine ⟨n, hn, ?_⟩
  apply Subtype.ext
  push_cast
  exact hxn

end G
end PadicSections
