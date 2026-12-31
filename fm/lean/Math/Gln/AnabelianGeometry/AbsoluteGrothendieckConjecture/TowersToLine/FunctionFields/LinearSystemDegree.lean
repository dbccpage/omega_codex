import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

theorem hyperplaneSectionPullback_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : HyperplaneSectionPullback k M := by
  intro M' _ _ _ _ _ ι m m' f f' hm hf hf' hspan
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hι0 : ∀ i, ι (f i) ≠ 0 := fun i => (map_ne_zero ι).2 (hf.ne_zero i)
  obtain ⟨r', rfl⟩ : ∃ r', m' = r' + 1 := by
    rcases m' with _ | r'
    · exfalso
      have h := hspan 0
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
      exact hι0 0 h
    · exact ⟨r', rfl⟩
  let _ : Algebra M M' := ι.toRingHom.toAlgebra
  have _ : IsScalarTower (RatFunc k) M M' := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have _ : FiniteDimensional M M' := Module.Finite.right (RatFunc k) M M'
  have _ : IsScalarTower k M M' := IsScalarTower.of_algebraMap_eq fun c => by
    show _ = ι _
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) M, ι.commutes, ← IsScalarTower.algebraMap_apply]
  have hpull := sysDeg_algebraMap_eq_finrank_mul (k := k) (F := M) (F' := M') f
  have hle : sysDeg k (fun i => algebraMap M M' (f i)) ≤ sysDeg k f' := by
    unfold sysDeg
    rw [neg_le_neg_iff]
    apply finsum_le_finsum' (finite_support_iInf_ord f') (finite_support_iInf_ord _)
    intro V'
    apply le_ciInf
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan i)
    have h := ord_sum_ge V' Finset.univ (fun j => c j • f' j) (n := ⨅ j, ord V' (f' j)) (fun j _ => by
      by_cases hcj : c j = 0
      · left
        rw [hcj, zero_smul]
      · right
        rw [ord_smul V' hcj]
        exact iInf_ord_le_ord V' f' j)
    rw [hc] at h
    exact h.resolve_left (hι0 i)
  have hfr := Module.finrank_mul_finrank (RatFunc k) M M'
  rw [← hfr, Nat.cast_mul, mul_assoc, ← hpull]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
