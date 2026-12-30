import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.TorsionCount

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem fix_index_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) [FiniteDimensional K E] : E.fixingSubgroup.index ≠ 0 := by
  classical
  have hfin : Finite ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) := by
    let f : (L ≃ₐ[K] L) ⧸ E.fixingSubgroup → (E →ₐ[K] L) := fun q =>
      Quotient.liftOn' q (fun g => ((g : L →ₐ[K] L).comp E.val)) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply, IntermediateField.mem_fixingSubgroup_iff] at hab
        ext x
        have h := hab x x.2
        simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgEquiv.coe_toAlgHom]
        rw [AlgEquiv.mul_apply] at h
        have := congrArg a h
        simpa using this.symm)
    refine Finite.of_injective f ?_
    intro q1 q2 hq
    induction q1 using QuotientGroup.induction_on with | H a => ?_
    induction q2 using QuotientGroup.induction_on with | H b => ?_
    rw [QuotientGroup.eq, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := congrArg (fun φ : E →ₐ[K] L => φ ⟨x, hx⟩) hq
    simp only [f, Quotient.liftOn'_mk'', QuotientGroup.mk, AlgHom.comp_apply,
      IntermediateField.coe_val, AlgEquiv.coe_toAlgHom] at h
    rw [AlgEquiv.mul_apply, ← h]
    simp
  exact Subgroup.index_ne_zero_of_finite

theorem algEquiv_pow_apply_eq_self {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : L ≃ₐ[K] L) (x : L) (h : s x = x) : ∀ n : ℕ, (s ^ n) x = x
  | 0 => by simp
  | n + 1 => by rw [pow_succ, AlgEquiv.mul_apply, h, algEquiv_pow_apply_eq_self s x h n]

theorem idx_holds : GeometricImageFiniteIndex := by
  intro p _ F _ _ _ c ka K' _ _ _ _ _ _ th j hInp K'' hK''
  obtain ⟨U, hUo, h1U, hU⟩ := hInp.2.2.2.2.1
  obtain ⟨E, hE, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) U).1 (hUo.mem_nhds h1U)
  have hn2 := fix_index_ne_zero E
  have hn1 := fix_index_ne_zero K''
  refine ⟨E.fixingSubgroup.index * K''.fixingSubgroup.index,
    Nat.mul_pos (Nat.pos_of_ne_zero hn2) (Nat.pos_of_ne_zero hn1), ?_⟩
  intro s hs
  obtain ⟨a, ha0, ha, hsa⟩ := E.fixingSubgroup.exists_pow_mem_of_index_ne_zero hn2 s
  obtain ⟨g, hg, hgs⟩ := hU (s ^ a) (hEU hsa) (fun x hx => algEquiv_pow_apply_eq_self s x (hs x hx) a)
  obtain ⟨b, hb0, hb, hgb⟩ := K''.fixingSubgroup.exists_pow_mem_of_index_ne_zero hn1 g
  refine ⟨a * b, Nat.mul_pos ha0 hb0, Nat.mul_le_mul ha hb, g ^ b,
    ⟨Subgroup.mem_top _, fun x hx => algEquiv_pow_apply_eq_self g x (hg.2 x hx) b⟩, hgb, ?_⟩
  rw [map_pow, hgs, ← pow_mul]

end SUnitExceptionalSet
end G
end PadicSections
