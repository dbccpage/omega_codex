import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.IntegrallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.TableBaseChange

noncomputable section

namespace PadicSections
namespace V

open scoped IntermediateField.algebraAdjoinAdjoin

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}

theorem indep_poly (hi : LinearIndependent K (TableMonomial x om)) :
    LinearIndependent (Algebra.adjoin K {x}) om := by
  rw [linearIndependent_iff'] at hi
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hex : ∀ i, ∃ q : Polynomial K, Polynomial.aeval x q = ((g i : Algebra.adjoin K {x}) : F) :=
    fun i => (AlgHom.mem_range _).1
      (by rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (g i).2)
  choose p hp using hex
  set N := (Finset.univ.sup fun i => (p i).natDegree) + 1 with hNdef
  have hN : ∀ i, (p i).natDegree < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  have key : ∑ ab ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin (m + 1))),
      (p ab.2).coeff ab.1 • TableMonomial x om ab = 0 := by
    rw [Finset.sum_product_right, ← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, ← hp j, Polynomial.aeval_eq_sum_range' (hN j), Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [TableMonomial, smul_eq_mul]
  have hz := hi _ _ key
  have hp0 : p i = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < N
    · exact hz (n, i) (Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_univ _⟩)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN i) (not_lt.1 hn))
  apply Subtype.ext
  rw [← hp i, hp0, map_zero]
  rfl

theorem linearIndependent_adjoin_of_tableMonomial (hi : LinearIndependent K (TableMonomial x om)) :
    LinearIndependent (IntermediateField.adjoin K {x}) om :=
  (LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) (IntermediateField.adjoin K {x})).1
    (indep_poly hi)


theorem span_adjoin_tableBasis_eq_top (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    Submodule.span (IntermediateField.adjoin K {x}) (Set.range om) = ⊤ := by
  set E := IntermediateField.adjoin K {x} with hEdef
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self K x
  have hrE : SatisfiesMulTable (algebraMap E F) (fun i j k => (c i j k).map (algebraMap K E)) x om :=
    satisfiesMulTable_map (algebraMap K E) (algebraMap E F) (by rwa [← IsScalarTower.algebraMap_eq])
  have hS : TableMonomialSpan E x om = Submodule.span E (Set.range om) := by
    apply le_antisymm
    · rw [TableMonomialSpan, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have : TableMonomial x om a = ((⟨x, hxE⟩ : E) ^ a.1) • om a.2 := by
        rw [Algebra.smul_def]; simp [TableMonomial]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : TableMonomial x om (0, i) = om i := by simp [TableMonomial]
      rw [SetLike.mem_coe, ← this]
      exact tableMonomial_mem _
  have hadj := toSubmodule_adjoin_eq_tableMonomialSpan hrE
  have hint : ∀ y ∈ insert x (Set.range om), IsAlgebraic E y := by
    rintro y (h | ⟨i, rfl⟩)
    · rw [h]
      have : algebraMap E F ⟨x, hxE⟩ = x := rfl
      rw [← this]
      exact isAlgebraic_algebraMap _
    · refine (IsIntegral.of_mem_of_fg (Algebra.adjoin E (insert x (Set.range om))) ?_ _
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))).isAlgebraic
      rw [hadj, hS]
      exact Submodule.fg_span (Set.finite_range om)
  have htop : IntermediateField.adjoin E (insert x (Set.range om)) = ⊤ := by
    rw [eq_top_iff]
    have hle : IntermediateField.adjoin K (insert x (Set.range om)) ≤
        (IntermediateField.adjoin E (insert x (Set.range om))).restrictScalars K :=
      IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin E _ hy
    rw [hg] at hle
    intro y _
    exact hle IntermediateField.mem_top
  have h2 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hint
  rw [htop, IntermediateField.top_toSubalgebra] at h2
  rw [← hS, ← hadj, ← h2, Algebra.top_toSubmodule]

def RatFuncAdjoinBasis (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hi : LinearIndependent K (TableMonomial x om))
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    Module.Basis (Fin (m + 1)) (IntermediateField.adjoin K {x}) F :=
  Module.Basis.mk (linearIndependent_adjoin_of_tableMonomial hi) (by rw [span_adjoin_tableBasis_eq_top hr hg])

theorem finrank_adjoin_eq_of_tableMonomial (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hi : LinearIndependent K (TableMonomial x om))
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    Module.finrank (IntermediateField.adjoin K {x}) F = m + 1 := by
  rw [Module.finrank_eq_card_basis (RatFuncAdjoinBasis hr hi hg), Fintype.card_fin]

theorem isAlgebraic_adjoin_of_tableMonomial (hr : SatisfiesMulTable (algebraMap K F) c x om)
    (hi : LinearIndependent K (TableMonomial x om))
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K {x}) F := by
  have := Module.Finite.of_basis (RatFuncAdjoinBasis hr hi hg)
  infer_instance

end

end V
end PadicSections
