import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.TeichmullerModPrime

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem teichmullerModP_surjective (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (hadd : IsAdditiveModMaximalIdeal om) : Function.Surjective (TeichmullerModP k om hadd) := by
  let T : Subring (PadicAlgCl p) := ((TeichmullerModP k om hadd).range.comap
    (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))}))).map (TeichmullerWittSubring k om (Nat.card k)).subtype
  have hq := two_le_natCard_finiteField k
  obtain ⟨g, hg⟩ := exists_generator_isPrimitiveRoot_algebraMap k
  have hle : TeichmullerWittSubring k om (Nat.card k) ≤ T := by
    show Subring.closure _ ≤ T
    rw [Subring.closure_le]
    rintro y (⟨a, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hyW : ((a : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om (Nat.card k) :=
        Subring.subset_closure (Or.inl ⟨a, Set.mem_univ _, rfl⟩)
      refine ⟨⟨_, hyW⟩, ?_, rfl⟩
      obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range a
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
      obtain ⟨b, hb⟩ := hm
      have hbW : ((b : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om (Nat.card k) :=
        Subring.subset_closure (Or.inl ⟨b, Set.mem_univ _, rfl⟩)
      refine ⟨(m : k), ?_⟩
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton']
      refine ⟨-⟨_, hbW⟩, Subtype.ext ?_⟩
      have := congrArg (fun t : ℤ_[p] => ((t : ℚ_[p]) : PadicAlgCl p)) hb
      push_cast at this ⊢
      have h2 : (algebraMap ℚ_[p] (PadicAlgCl p)) (b : ℚ_[p]) * (p : PadicAlgCl p) =
          (algebraMap ℚ_[p] (PadicAlgCl p)) (a : ℚ_[p]) - (m : PadicAlgCl p) := this
      linear_combination -h2
    · have hyW : om.om x ∈ TeichmullerWittSubring k om (Nat.card k) := Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
      refine ⟨⟨_, hyW⟩, ?_, rfl⟩
      by_cases x0 : x = 0
      · subst x0
        refine ⟨0, ?_⟩
        rw [map_zero, ← map_zero (Ideal.Quotient.mk _)]
        congr 1
        exact Subtype.ext (by simp [om.zero])
      have hx' : x ^ Nat.card k = x := hx
      have h1 : x ^ (Nat.card k - 1) = 1 := by
        apply mul_right_cancel₀ x0
        rw [← pow_succ, show Nat.card k - 1 + 1 = Nat.card k by omega, hx', one_mul]
      have : NeZero (Nat.card k - 1) := ⟨by omega⟩
      obtain ⟨i, -, hi⟩ := hg.eq_pow_of_pow_eq_one h1
      subst hi
      refine ⟨g ^ i, ?_⟩
      change Ideal.Quotient.mk _ (⟨_, teichmuller_mem_wittRing_card k om (g ^ i)⟩ : TeichmullerWittSubring k om (Nat.card k)) = _
      congr 1
      exact Subtype.ext (by simp [map_pow])
  intro y
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨w2, hw2, hw⟩ := hle w.2
  have : w2 = w := Subtype.ext hw
  subst this
  obtain ⟨a, ha⟩ := hw2
  exact ⟨a, ha⟩

theorem exists_residueMap_teichmuller_eq (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
    (hadd : IsAdditiveModMaximalIdeal om) :
    ∃ φ : TeichmullerWittSubring k om (Nat.card k) →+* k, Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))} ∧
      ∀ (a : k) (h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om (Nat.card k)),
        φ ⟨_, h⟩ = a := by
  have hI := isMaximal_span_prime_wittRing k om
  haveI : Nontrivial (TeichmullerWittSubring k om (Nat.card k) ⧸ Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))}) :=
    Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  let e := RingEquiv.ofBijective (TeichmullerModP k om hadd)
    ⟨(TeichmullerModP k om hadd).injective, teichmullerModP_surjective k om hadd⟩
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _),
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  · intro a h
    show e.symm (Ideal.Quotient.mk _ ⟨_, h⟩) = a
    rw [RingEquiv.symm_apply_eq]
    rfl

end Hzk
end G
end PadicSections
