import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.MonomialSubalgebra

noncomputable section

namespace PadicSections
namespace V

section
variable {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)

abbrev TableRingVarX : MulTableRing K m c := Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)

abbrev TableRingVarOmega (i : Fin (m + 1)) : MulTableRing K m c :=
  Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i))

theorem satisfiesMulTable_mulTableRing :
    SatisfiesMulTable (algebraMap K (MulTableRing K m c)) c (TableRingVarX c) (TableRingVarOmega c) := by
  have hz : ∀ p ∈ MulTableRelations K m c, Ideal.Quotient.mk (MulTableRelations K m c) p = 0 :=
    fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 hp
  have hC : (Ideal.Quotient.mk (MulTableRelations K m c)).comp MvPolynomial.C =
      algebraMap K (MulTableRing K m c) := by
    ext a; rfl
  refine ⟨?_, fun i j => ?_⟩
  · have := hz _ (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  · have := hz _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.hom_eval₂, hC]

theorem mulTableMonomial_eq_tableMonomial (a : ℕ × Fin (m + 1)) :
    MulTableMonomial K m c a = TableMonomial (TableRingVarX c) (TableRingVarOmega c) a := by
  simp [MulTableMonomial, TableMonomial, map_mul, map_pow]

theorem tableMonomialSpan_tableRing_eq_top : TableMonomialSpan K (TableRingVarX c) (TableRingVarOmega c) = ⊤ := by
  have h : Algebra.adjoin K (insert (TableRingVarX c) (Set.range (TableRingVarOmega c))) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      cases v with
      | none => exact Algebra.subset_adjoin (Set.mem_insert _ _)
      | some i => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  rw [← toSubmodule_adjoin_eq_tableMonomialSpan (satisfiesMulTable_mulTableRing c), h, Algebra.top_toSubmodule]

variable {R : Type*} [CommRing R] [Algebra K R] {x : R} {om : Fin (m + 1) → R}

theorem aeval_eval₂ (p : Polynomial K) :
    MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om) (p.eval₂ MvPolynomial.C (MvPolynomial.X none)) =
      p.eval₂ (algebraMap K R) x := by
  have h := Polynomial.hom_eval₂ p MvPolynomial.C
    (MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om)).toRingHom (MvPolynomial.X none)
  have hc : (MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om)).toRingHom.comp MvPolynomial.C =
      algebraMap K R := RingHom.ext fun a => by simp
  rw [hc] at h
  simpa using h

def TableRingAlgHom (hr : SatisfiesMulTable (algebraMap K R) c x om) : MulTableRing K m c →ₐ[K] R :=
  Ideal.Quotient.liftₐ (MulTableRelations K m c) (MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om))
    (by
      have hle : MulTableRelations K m c ≤
          RingHom.ker (MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om)).toRingHom := by
        refine Ideal.span_le.2 ?_
        rintro _ (h | ⟨⟨i, j⟩, rfl⟩)
        · rw [Set.mem_singleton_iff.1 h]
          simp [hr.1]
        · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_sub, map_mul, map_sum, MvPolynomial.aeval_X, aeval_eval₂]
          simp only [Option.elim]
          rw [hr.2 i j, sub_self]
      exact fun a ha => hle ha)

theorem tableRingAlgHom_mk (hr : SatisfiesMulTable (algebraMap K R) c x om)
    (p : MvPolynomial (MulTableVar m) K) :
    TableRingAlgHom c hr (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun v : MulTableVar m => v.elim x om) p := rfl

theorem tableRingAlgHom_mono (hr : SatisfiesMulTable (algebraMap K R) c x om) (a : ℕ × Fin (m + 1)) :
    TableRingAlgHom c hr (MulTableMonomial K m c a) = TableMonomial x om a := by
  rw [MulTableMonomial, tableRingAlgHom_mk]
  simp [TableMonomial]


theorem exists_eq_sum_smul_mulTableMonomial (q : MulTableRing K m c) : ∃ l : ℕ × Fin (m + 1) →₀ K,
    q = l.sum fun a r => r • MulTableMonomial K m c a := by
  have hq : q ∈ TableMonomialSpan K (TableRingVarX c) (TableRingVarOmega c) := by
    rw [tableMonomialSpan_tableRing_eq_top]; trivial
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hq
  refine ⟨l, ?_⟩
  rw [← hl]
  simp only [mulTableMonomial_eq_tableMonomial]

theorem tableRingAlgHom_sum (hr : SatisfiesMulTable (algebraMap K R) c x om) (l : ℕ × Fin (m + 1) →₀ K) :
    TableRingAlgHom c hr (l.sum fun a r => r • MulTableMonomial K m c a) =
      Finsupp.linearCombination K (TableMonomial x om) l := by
  rw [map_finsuppSum, Finsupp.linearCombination_apply]
  simp only [map_smul, tableRingAlgHom_mono]

theorem tableRingAlgHom_inj (hr : SatisfiesMulTable (algebraMap K R) c x om)
    (hi : LinearIndependent K (TableMonomial x om)) :
    Function.Injective (TableRingAlgHom c hr) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨l, rfl⟩ := exists_eq_sum_smul_mulTableMonomial c q
  rw [tableRingAlgHom_sum] at hq
  rw [linearIndependent_iff.1 hi l hq]
  simp

theorem tableRingAlgHom_range (hr : SatisfiesMulTable (algebraMap K R) c x om) :
    (TableRingAlgHom c hr).range = Algebra.adjoin K (insert x (Set.range om)) := by
  apply Subalgebra.toSubmodule_injective
  rw [toSubmodule_adjoin_eq_tableMonomialSpan hr]
  apply le_antisymm
  · intro y hy
    rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at hy
    obtain ⟨q, rfl⟩ := hy
    obtain ⟨l, rfl⟩ := exists_eq_sum_smul_mulTableMonomial c q
    rw [tableRingAlgHom_sum, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (tableMonomial_mem a)
  · rw [TableMonomialSpan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨MulTableMonomial K m c a, tableRingAlgHom_mono c hr a⟩

theorem isIntegrallyClosed_adjoin_of_mulTableRing [IsDomain R] (hr : SatisfiesMulTable (algebraMap K R) c x om)
    (hi : LinearIndependent K (TableMonomial x om)) [IsIntegrallyClosed (MulTableRing K m c)] :
    IsIntegrallyClosed (Algebra.adjoin K (insert x (Set.range om))) := by
  rw [← tableRingAlgHom_range c hr]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective _ (tableRingAlgHom_inj c hr hi)).toRingEquiv

end

end V
end PadicSections
