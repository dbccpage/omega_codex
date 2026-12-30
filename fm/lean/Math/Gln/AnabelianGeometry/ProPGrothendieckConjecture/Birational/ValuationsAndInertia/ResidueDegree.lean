import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem trdeg_eq_of_algebraicIndependent_adjoin {L κ Ω : Type} [Field L] [Field κ] [Field Ω] [Algebra L κ] [Algebra κ Ω] [Algebra L Ω] [IsScalarTower L κ Ω] {S : Set Ω} {j : ℕ} {t : Fin j → Ω}
    (i : AlgebraicIndependent κ t) (h : S ⊆ adjoin κ (Set.range t)) (a : Algebra.IsAlgebraic (adjoin L S) Ω) : Algebra.trdeg κ Ω = j := by
  have l : adjoin L S ≤ (adjoin κ (Set.range t)).restrictScalars L := adjoin_le_iff.2 h
  let _ : Algebra (adjoin L S) (adjoin κ (Set.range t)) := ((adjoin L S).val.toRingHom.codRestrict (adjoin κ (Set.range t)) fun x => l x.2).toAlgebra
  have : IsScalarTower (adjoin L S) (adjoin κ (Set.range t)) Ω := .of_algebraMap_eq fun _ => rfl
  rw [← (i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.tower_top (K := adjoin L S) _))).cardinalMk_eq_trdeg, Cardinal.mk_fin]
theorem trdeg_tower_add (L κ Ω : Type) [Field L] [Field κ] [Field Ω] [Algebra L κ] [Algebra κ Ω] [Algebra L Ω] [IsScalarTower L κ Ω] :
    Algebra.trdeg L Ω = Algebra.trdeg L κ + Algebra.trdeg κ Ω := (trdeg_add_eq L κ).symm
theorem residueFieldValueGroup_of_independence (ab : ValuationIndependenceStatement) : ResidueFieldValueGroupDimension := by
  rintro X U V j t ⟨h1, h2, h3⟩
  have : IsAlgClosed (algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω) := IsAlgClosure.isAlgClosed (adjoin X.L (U : Set X.Ω))
  have m : ∀ x, x ∈ algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω ↔ X.IsAlgebraicOverAdjoin U x := fun x => mem_algebraicClosure_iff
  have z : Algebra.trdeg (adjoin X.L (U : Set X.Ω)) (algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω) = 0 := trdeg_eq_zero
  generalize algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω = κ at this m z
  replace ab := fun j (t : Fin j → X.Ω) (h : IsMulIndependentModulo t (V.valuation · = 1)) => ab κ X.Ω V j t ⟨h.1, fun c ⟨a, e⟩ => h.2 c (e.trans (by
    have n : V.valuation a ≠ 0 := fun o => Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (h.1 i)) ((map_eq_zero _).1 (e.trans o))
    have := (V.valuation_le_one_iff _).2 (h1 _ ((m _).1 (inv_mem a.2)))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 n)] at this
    exact le_antisymm ((V.valuation_le_one_iff _).2 (h1 _ ((m _).1 a.2))) this))⟩
  have : IsScalarTower X.L κ X.Ω := .of_algebraMap_eq fun _ => rfl
  have d := trdeg_eq_of_algebraicIndependent_adjoin (ab j t h2).1 (Set.union_subset
    (fun x o => (adjoin κ (Set.range t)).algebraMap_mem ⟨x, κ.algebraMap_mem ⟨x, subset_adjoin _ _ o⟩⟩) (subset_adjoin κ _)) h3
  have n : ∀ s : Fin (j + 1) → X.Ω, ¬ AlgebraicIndependent κ s := fun s h => by
    have := h.cardinalMk_le_trdeg
    rw [d, Cardinal.mk_fin, Nat.cast_le] at this
    omega
  refine ⟨fun x o => by_contra fun a => n _ ((ab j t h2).2 x o fun c b => a ⟨c, (m _).1 c.2, b⟩), fun x o => by_contra fun a => n _ (ab _ (Fin.cons x t) ⟨Fin.cases o h2.1, fun c e => ?_⟩).1, ?_⟩
  · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_mul] at e
    obtain c0 | c0 := eq_or_ne (c 0) 0
    · rw [c0, zpow_zero, map_one, one_mul] at e
      exact funext (Fin.cases c0 (congrFun (h2.2 _ e)))
    · refine (a ⟨(c 0 * c 0).toNat, by have := mul_self_pos.2 c0; omega, fun i => c i.succ * -c 0, ?_⟩).elim
      rw [← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg _), zpow_mul, map_zpow₀, eq_inv_of_mul_eq_one_left e, inv_zpow', ← map_zpow₀, ← Finset.prod_zpow]
      simp only [zpow_mul]
  · have a := trdeg_add_eq X.L X.F (A := X.Ω)
    rw [trdeg_eq_zero (R := X.F), add_zero, trdeg_tower_add X.L (adjoin X.L (U : Set X.Ω)) X.Ω, trdeg_tower_add (adjoin X.L (U : Set X.Ω)) κ X.Ω, z, d, zero_add] at a
    exact a
end ProPGrothendieck.Birational₂
