import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.CoefficientTables

noncomputable section

namespace PadicSections
namespace G
namespace CurveFamilyFromCoefficients

open Polynomial B UltralimitFunctionField BivariateCoefficientTable SpecialisationStatements

theorem polyOf_natDegree {K : Type} [CommRing K] (m e : ℕ) (cf : ℕ → ℕ → K) :
    (polyOf m e cf).natDegree ≤ m := by
  unfold polyOf
  refine natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))

theorem family (hB : PlaneCurveFunctionFieldStatement) (k0 : Type) [Field k0] (hk0 : IsAlgClosed k0) (U : Ultrafilter ℕ)
    (m e : ℕ) (hm : 1 ≤ m) (cf : ℕ → ℕ → ℕ → k0) (a0 : ℕ) (ha0 : a0 < e + 1)
    (hgood : ∀ᶠ i in (U : Filter ℕ), cf i a0 m ≠ 0) :
    ∃ (Li : ℕ → Type) (_ : ∀ i, Field (Li i)) (_ : ∀ i, Algebra k0 (Li i)) (g' m' : ℕ)
      (idx : ℕ → ℕ) (t y : ∀ i, Li i),
      (∀ᶠ i in (U : Filter ℕ), idx i = i) ∧ Std (k := fun _ => k0) (L := Li) (g' : ℤ) ∧ 1 ≤ m' ∧
      (∀ i, functionDegree₂ k0 (Li i) (t i) = m') ∧ (∀ i, functionDegree₂ k0 (Li i) (y i) ≤ e) ∧
      (∀ i, LinearIndependent (IntermediateField.adjoin k0 ({t i} : Set (Li i)))
        (fun b : Fin m' => y i ^ (b : ℕ))) ∧
      ∀ i, ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1),
        algebraMap k0 (Li i) (cf (idx i) a b) * t i ^ a * y i ^ b = 0 := by
  classical
  let Gi : ℕ → Polynomial (Polynomial k0) := fun i => polyOf m e (fun a b => cf i a b)
  have hcoef : ∀ i, cf i a0 m ≠ 0 → (Gi i).coeff m ≠ 0 := fun i hi h0 => by
    apply hi
    have := polyOf_coeff_coeff m e (fun a b => cf i a b) ha0 (Nat.lt_succ_self m)
    rw [← this]
    show ((Gi i).coeff m).coeff a0 = 0
    rw [h0, coeff_zero]
  have hdata : ∀ i, cf i a0 m ≠ 0 → ∃ (L0 : Type) (_ : Field L0) (_ : Algebra k0 L0) (t y : L0),
      B.IsFunField k0 L0 ∧ Transcendental k0 t ∧
      (Gi i).eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0 ∧
      IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤ ∧
      1 ≤ functionDegree₂ k0 L0 t ∧ functionDegree₂ k0 L0 t ≤ (Gi i).natDegree ∧ functionDegree₂ k0 L0 y ≤ e ∧
      LinearIndependent (IntermediateField.adjoin k0 ({t} : Set L0))
        (fun b : Fin (functionDegree₂ k0 L0 t) => y ^ (b : ℕ)) ∧
      ∃ g : ℕ, B.IsGenus k0 L0 g ∧ g ≤ (Gi i).natDegree * e := fun i hi => by
    have hc := hcoef i hi
    refine hB k0 hk0 (Gi i) e (fun h => hc (by rw [h, coeff_zero])) ?_
      (polyOf_natDegree_coeff m e _)
    exact hm.trans (le_natDegree_of_ne_zero hc)
  choose L0 fL aL tt yy hfun htr hev htop hd1 hdm hdy hli gg hgg hgle using hdata
  have hdegG : ∀ i, (Gi i).natDegree ≤ m := fun i => polyOf_natDegree m e _
  let F1 : ℕ → ℕ := fun i => if h : cf i a0 m ≠ 0 then functionDegree₂ k0 (L0 i h) (tt i h) else 0
  let F2 : ℕ → ℕ := fun i => if h : cf i a0 m ≠ 0 then gg i h else 0
  obtain ⟨m', -, hm'⟩ := ae_const U F1 m (by
    filter_upwards [hgood] with i hi
    simp only [F1, dif_pos hi]
    exact (hdm i hi).trans (hdegG i))
  obtain ⟨g', -, hg'⟩ := ae_const U F2 (m * e) (by
    filter_upwards [hgood] with i hi
    simp only [F2, dif_pos hi]
    exact (hgle i hi).trans (Nat.mul_le_mul_right e (hdegG i)))
  let good' : ℕ → Prop := fun i => ∃ h : cf i a0 m ≠ 0, functionDegree₂ k0 (L0 i h) (tt i h) = m' ∧ gg i h = g'
  have hgood' : ∀ᶠ i in (U : Filter ℕ), good' i := by
    filter_upwards [hgood, hm', hg'] with i h1 h2 h3
    simp only [F1, F2, dif_pos h1] at h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨i0, hi0⟩ := hgood'.exists
  let idx : ℕ → ℕ := fun i => if good' i then i else i0
  have hidx : ∀ i, good' (idx i) := fun i => by
    by_cases h : good' i
    · simp only [idx, if_pos h]; exact h
    · simp only [idx, if_neg h]; exact hi0
  have hm'1 : 1 ≤ m' := by
    obtain ⟨h, h1, -⟩ := hi0
    rw [← h1]; exact hd1 i0 h
  refine ⟨fun i => L0 (idx i) (hidx i).1, fun i => fL _ _, fun i => aL _ _, g', m', idx,
    fun i => tt (idx i) (hidx i).1, fun i => yy (idx i) (hidx i).1, ?_, ?_, hm'1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood'] with i hi
    simp only [idx, if_pos hi]
  · intro i
    refine ⟨hk0, hfun _ _, ?_⟩
    have := hgg (idx i) (hidx i).1
    rw [(hidx i).2.2] at this
    exact this
  · intro i
    exact (hidx i).2.1
  · intro i
    exact hdy _ _
  · intro i
    have h1 := hli (idx i) (hidx i).1
    have e1 : functionDegree₂ k0 (L0 (idx i) (hidx i).1) (tt (idx i) (hidx i).1) = m' := (hidx i).2.1
    have := h1.comp (Fin.cast e1.symm) (Fin.cast_injective _)
    exact this
  · intro i
    have h := hev (idx i) (hidx i).1
    rw [← eval_map, polyOf_eval] at h
    simpa using h

end CurveFamilyFromCoefficients
end G
end PadicSections
