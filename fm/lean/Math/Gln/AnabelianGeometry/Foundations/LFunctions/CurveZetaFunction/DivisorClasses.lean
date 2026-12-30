import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.EffectiveDivisorsInClass

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

abbrev DivisorClassGroup (ka K : Type) [Field ka] [Field K] [Algebra ka K] : Type := B.HDiv ka K ⧸ B.Prin ka K

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def divisorClassDegree (hbase : FunctionFieldBasicProperties ka K) : DivisorClassGroup ka K →+ ℤ :=
  QuotientAddGroup.lift (B.Prin ka K) (B.degHom ka K) fun D hD => by
    obtain ⟨f, hf, hfD⟩ := hD
    exact (AddMonoidHom.mem_ker).2 (hbase.2.2.2.2.2.1 f D hf hfD)

theorem divisorClassDegree_mk (hbase : FunctionFieldBasicProperties ka K) (D : B.HDiv ka K) :
    divisorClassDegree hbase (D : DivisorClassGroup ka K) = D.deg := rfl

def divisorClassDim (c : DivisorClassGroup ka K) : ℕ := Module.finrank ka (B.LSp (Quotient.out c : B.HDiv ka K))

theorem divisorClass_mk_eq_mk_iff (D E : B.HDiv ka K) : (E : DivisorClassGroup ka K) = (D : DivisorClassGroup ka K) ↔ E - D ∈ B.Prin ka K := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

theorem divisorClass_mk_out (c : DivisorClassGroup ka K) : ((Quotient.out c : B.HDiv ka K) : DivisorClassGroup ka K) = c :=
  QuotientAddGroup.out_eq' c

theorem divisorClassDim_eq_finrank (hbase : FunctionFieldBasicProperties ka K) {D : B.HDiv ka K} {c : DivisorClassGroup ka K} (h : (D : DivisorClassGroup ka K) = c) :
    divisorClassDim c = Module.finrank ka (B.LSp D) := by
  have h2 : ((Quotient.out c : B.HDiv ka K) : DivisorClassGroup ka K) = (D : DivisorClassGroup ka K) := by rw [divisorClass_mk_out, h]
  rw [divisorClass_mk_eq_mk_iff] at h2
  unfold divisorClassDim
  rw [← finrank_riemannRochSpace_add_principal₂ hbase.1 hbase.2.2.2.2.1 h2 D, add_sub_cancel]

theorem finite_divisorClass_degree_eq (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) :
    {c : DivisorClassGroup ka K | divisorClassDegree hbase c = k}.Finite := by
  obtain ⟨S, hS⟩ := hfp.2.1 k
  refine (S.finite_toSet.image fun D : B.HDiv ka K => (D : DivisorClassGroup ka K)).subset ?_
  intro c hc
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨D', hD', hDD⟩ := hS D hc
  exact ⟨D', hD', ((divisorClass_mk_eq_mk_iff D' D).2 hDD).symm⟩

theorem ncard_effective_in_class_mul_add_one [Finite ka] (hbase : FunctionFieldBasicProperties ka K) (c : DivisorClassGroup ka K) :
    {E : B.HDiv ka K | 0 ≤ E ∧ (E : DivisorClassGroup ka K) = c}.ncard * (Nat.card ka - 1) + 1 =
      Nat.card ka ^ divisorClassDim c := by
  have hs : {E : B.HDiv ka K | 0 ≤ E ∧ (E : DivisorClassGroup ka K) = c} =
      {E : B.HDiv ka K | 0 ≤ E ∧ E - Quotient.out c ∈ B.Prin ka K} := by
    ext E
    simp only [Set.mem_ofPred_eq]
    rw [← divisorClass_mk_eq_mk_iff, divisorClass_mk_out]
  rw [hs, ncard_effective_linearly_equivalent_mul_add_one hbase]
  rfl

theorem effectiveDivisorCount_eq_sum_divisorClass (hbase : FunctionFieldBasicProperties ka K) (hfp : DivisorPlaceFiniteness ka K) (k : ℤ) :
    effectiveDivisorCount ka K k = ∑ c ∈ (finite_divisorClass_degree_eq hbase hfp k).toFinset,
      {E : B.HDiv ka K | 0 ≤ E ∧ (E : DivisorClassGroup ka K) = c}.ncard := by
  have hF := hfp.1 k
  unfold effectiveDivisorCount
  rw [← hF.coe_toFinset, Set.ncard_coe_finset]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun E : B.HDiv ka K => (E : DivisorClassGroup ka K))
    (t := (finite_divisorClass_degree_eq hbase hfp k).toFinset)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Set.Finite.mem_toFinset] at hc
    rw [← Set.ncard_coe_finset]
    congr 1
    ext E
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, ?_⟩, h⟩
      rw [← divisorClassDegree_mk hbase, h]; exact hc
  · intro E hE
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hE ⊢
    rw [Set.mem_ofPred_eq, divisorClassDegree_mk]; exact hE.2

end FunctionFieldLFunctionRoots
end G
end PadicSections
