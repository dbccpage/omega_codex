import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial
open scoped Classical
theorem ex_one {F : Type} [Field F] (V : ValuationSubring F) (x : F) : V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨fun z => by simp [z] at h, by simp [h]⟩, fun h => le_antisymm h.2.1 ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2)⟩
theorem ex_fine {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (V : ValuationSubring Ω) {u : Ω} (t : Transcendental k u) (h : ∀ z ∈ k⟮u⟯, z ∈ V) :
    ∃ W ≤ V, (∀ c, algebraMap k Ω c ∈ W) ∧ W.valuation u < 1 := by
  have m : ∀ P : k[X], aeval u P ∈ k⟮u⟯ := fun P => algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton k u)
  have l := fun P => (V.valuation_le_one_iff _).2 (h _ (m P))
  have ad : ∀ {a b} (P Q : k[X]), V.valuation (a - aeval u P) < 1 → V.valuation (b - aeval u Q) < 1 → V.valuation (a + b - aeval u (P + Q)) < 1 := fun P Q c d => by
    rw [map_add, add_sub_add_comm]; exact V.valuation.map_add_lt c d
  have mu : ∀ {a b} (P Q : k[X]), V.valuation (a - aeval u P) < 1 → V.valuation (b - aeval u Q) < 1 → V.valuation (a * b - aeval u (P * Q)) < 1 := fun {a b} P Q c d => by
    rw [show a * b - aeval u (P * Q) = (a - aeval u P) * (b - aeval u Q) + (a - aeval u P) * aeval u Q + (b - aeval u Q) * aeval u P by rw [map_mul]; ring]
    refine V.valuation.map_add_lt (V.valuation.map_add_lt ?_ ?_) ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le c d.le, mul_lt_one_of_lt_of_le c (l Q), mul_lt_one_of_lt_of_le d (l P)]
  let A : Subring Ω :=
    { carrier := {a | ∃ P : k[X], V.valuation (a - aeval u P) < 1}
      mul_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨_, mu P Q a b⟩
      add_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨_, ad P Q a b⟩
      one_mem' := ⟨1, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨P, a⟩ => ⟨-P, by rwa [map_neg, neg_sub_neg, Valuation.map_sub_swap]⟩ }
  let I : Ideal A :=
    { carrier := {a | ∃ P : k[X], V.valuation (a.1 - aeval u (P * X)) < 1}
      add_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, (add_mul P Q X).symm ▸ ad _ _ a b⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun ⟨_, P, a⟩ _ ⟨Q, b⟩ => ⟨P * Q, (mul_assoc P Q X).symm ▸ mu _ _ a b⟩ }
  obtain ⟨W, a, b⟩ := I.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one I).2 fun ⟨P, c⟩ => c.ne (by
    rw [show (1 : A).1 - aeval u (P * X) = aeval u (1 - P * X) by simp]
    exact (ex_one V _).2 ⟨fun z => by simpa using congrArg (eval 0) (transcendental_iff.1 t _ z), h _ (m _), h _ (inv_mem (m _))⟩))
  exact ⟨W, ValuationSubring.nonunits_le_nonunits.1 fun x c => b ⟨⟨x, 0, by simpa using V.mem_nonunits_iff.1 c⟩, ⟨0, by simpa using V.mem_nonunits_iff.1 c⟩, rfl⟩, fun c => a ⟨C c, by simp⟩, b ⟨⟨u, X, by simp⟩, ⟨1, by simp⟩, rfl⟩⟩
variable (X : Fd)
theorem ex_cl (s : Set X.Ω) (x) : IsAlgebraic (adjoin X.L s) x ↔ x ∈ (AlgebraicIndependent.matroid X.L X.Ω).closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq, isAlgebraic_adjoin_iff]; rfl
theorem ex_st {U : Finset X.Ω} {u V j} {t : Fin j → X.Ω} (h : X.IsTranscendenceBasisValuation (insert u U) V t) (n : ¬ X.IsAlgebraicOverAdjoin U u) : ∃ W ≤ V, X.IsTranscendenceBasisValuation U W (Fin.cons u t : Fin (j + 1) → X.Ω) := by
  have a : ∀ z ∈ (algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω)⟮u⟯, z ∈ V := fun z m => h.1 z (by
    induction m using adjoin_induction with
    | mem y m => exact (ex_cl X _ _).2 (Matroid.mem_closure_of_mem' _ (Finset.mem_insert.2 (.inl m)) trivial)
    | algebraMap c => exact (ex_cl X _ _).2 (Matroid.closure_subset_closure _ (by simp) ((ex_cl X U c.1).1 (mem_algebraicClosure_iff.1 c.2)))
    | add _ _ _ _ a b => exact IsAlgebraic.add a b
    | inv _ _ a => exact IsAlgebraic.inv a
    | mul _ _ _ _ a b => exact IsAlgebraic.mul a b)
  have u0 : u ≠ 0 := fun z => n (z ▸ isAlgebraic_zero)
  obtain ⟨W, l, b, c⟩ := ex_fine V (fun i => n (i.restrictScalars _)) a
  refine ⟨W, l, fun x m => b ⟨x, mem_algebraicClosure_iff.2 m⟩, ⟨Fin.cases u0 h.2.1.1, fun e q => ?_⟩, ?_⟩
  · rw [Fin.prod_univ_succ] at q
    simp only [Fin.cons_zero, Fin.cons_succ] at q
    have v := (ex_one V _).2 (((ex_one W _).1 q).imp_right fun m => ⟨l m.1, l m.2⟩)
    rw [map_mul, map_zpow₀, (ex_one V u).2 ⟨u0, a _ (mem_adjoin_simple_self _ u), a _ (inv_mem (mem_adjoin_simple_self _ u))⟩, one_zpow, one_mul] at v
    have z := congrFun (h.2.1.2 _ v)
    simp only [z, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, map_zpow₀] at q
    exact funext (Fin.cases ((zpow_eq_one_iff_right₀ zero_le c.ne).1 q) z)
  · rw [Fin.range_cons, Set.union_insert, ← Set.insert_union, ← Finset.coe_insert]
    exact h.2.2
theorem ex_of (_ : ResidueFieldValueGroupDimension) : ValuationRefinementAndExistence := by
  refine ⟨fun X U V j t h U' s => ?_, fun X x n => ?_⟩
  · rw [← Finset.sdiff_union_of_subset s] at h
    generalize U \ U' = D at h
    induction D using Finset.induction_on generalizing V j with
    | empty => exact ⟨V, j, t, le_rfl, by simpa using h⟩
    | insert u D _ ih =>
      rw [Finset.insert_union] at h
      by_cases n : X.IsAlgebraicOverAdjoin (D ∪ U') u
      · have e := Matroid.closure_insert_eq_of_mem_closure ((ex_cl X _ _).1 n)
        refine ih V j t ⟨fun x m => h.1 x ((ex_cl X _ _).2 ?_), h.2.1, ⟨fun x => (ex_cl X _ _).2 ?_⟩⟩
        · rw [Finset.coe_insert, e]; exact (ex_cl X _ _).1 m
        · rw [← Matroid.closure_union_closure_left_eq, ← e, Matroid.closure_union_closure_left_eq, ← Finset.coe_insert]
          exact (ex_cl X _ _).1 (h.2.2.1 x)
      · obtain ⟨W, l, a⟩ := ex_st X h n
        obtain ⟨W', j', t', l', b⟩ := ih W _ _ a
        exact ⟨W', j', t', l'.trans l, b⟩
  obtain ⟨S, hS⟩ := X.fg
  have i : (AlgebraicIndependent.matroid X.L X.Ω).Indep {x} := AlgebraicIndependent.matroid_indep_iff.2 (algebraicIndependent_unique_type_iff.2 n)
  obtain ⟨B, b, m⟩ := i.subset_isBasis_of_subset (X := insert x S) (by simp) (Set.subset_univ _)
  lift B to Finset X.Ω using (S.finite_toSet.insert x).subset b.subset
  obtain ⟨W, -, a⟩ := ex_st X (U := B.erase x) (u := x) (V := ⊤) (t := ![]) ⟨fun _ _ => trivial, ⟨(·.elim0), fun _ _ => Subsingleton.elim _ _⟩, ⟨fun y => (ex_cl X _ _).2 (by
    rw [Finset.insert_erase (m rfl), Matrix.range_empty, Set.union_empty, b.closure_eq_closure]
    exact Matroid.closure_subset_closure _ (Set.subset_insert _ _) ((ex_cl X _ _).1 (hS ▸ X.g.1 y)))⟩⟩
    fun q => b.indep.notMem_closure_sdiff_of_mem (m rfl) (Finset.coe_erase x B ▸ (ex_cl X _ _).1 q)
  exact ⟨_, W, a⟩
end ProPGrothendieck.Birational₂
